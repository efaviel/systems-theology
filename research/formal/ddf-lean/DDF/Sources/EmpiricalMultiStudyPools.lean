import DDF.Sources.Schema

/-!
# Multi-study empirical sources and readings

Each source identifies its population, measurement procedure and units. The
first four tables reproduce the local corpus miner. A singleton interval stores
a count or a value at its reporting precision. Each wider interval identifies
its uncertainty measure or the population over which its endpoints vary.
When a source gives only endpoints, the labeled lower endpoint supplies the
reference point, so the table introduces no unreported central estimate.
-/

namespace DDF.Sources

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Corpus measurements and published estimates in their original units. -/
def empiricalMultiStudySources : List SourceRecord :=
  [ { id := "SRC.EMPM.ETCBC.DSS.QUMRAN_PRIMARY"
      title := "Preservation and lexical neighbors in the Qumran transcriptions"
      payload := .empirical
        { citation := "M. G. Abegg Jr., J. E. Bowley and E. M. Cook, ETCBC Dead Sea Scrolls, Text-Fabric v2.0.5 (CC BY-NC 4.0)."
          identifier := "DOI:10.5281/zenodo.3944788"
          studyDesign := "Classify word nodes by the number of sign slots marked in rec.tf. For lexical counts, require a word outside the biblical flag with at least one surviving sign and an unambiguous lexeme. Search the six positions on each side within the same scroll for the specified lexemes. Neighbors may include reconstructed signs."
          sampleOrScope := "1,001 scrolls, 11,182 fragments and 500,995 word nodes. The three preservation shares use all word nodes. The lexical counts use eligible targets, with YHWH, elohim and el_5 as divine neighbors."
          quantitativeBounds :=
            [ ("dss_total_scrolls",
                { lower := 1001
                  point := some 1001
                  upper := 1001
                  unit := "scrolls" })
            , ("dss_biblical_scrolls",
                { lower := 262
                  point := some 262
                  upper := 262
                  unit := "scrolls" })
            , ("dss_mixed_scrolls",
                { lower := 4
                  point := some 4
                  upper := 4
                  unit := "scrolls" })
            , ("dss_nonbiblical_scrolls",
                { lower := 735
                  point := some 735
                  upper := 735
                  unit := "scrolls" })
            , ("dss_total_fragments",
                { lower := 11182
                  point := some 11182
                  upper := 11182
                  unit := "fragments" })
            , ("dss_total_words",
                { lower := 500995
                  point := some 500995
                  upper := 500995
                  unit := "word nodes" })
            , ("dss_fully_extant_word_share",
                { lower := 47372 / 100199
                  point := some (47372 / 100199)
                  upper := 47372 / 100199
                  unit := "fraction of all word nodes" })
            , ("dss_partially_reconstructed_word_share",
                { lower := 8033 / 100199
                  point := some (8033 / 100199)
                  upper := 8033 / 100199
                  unit := "fraction of all word nodes" })
            , ("dss_fully_reconstructed_word_share",
                { lower := 44794 / 100199
                  point := some (44794 / 100199)
                  upper := 44794 / 100199
                  unit := "fraction of all word nodes" })
            , ("dss_nonbiblical_extant_bara_count",
                { lower := 53
                  point := some 53
                  upper := 53
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_bara_near_divine_6w",
                { lower := 7
                  point := some 7
                  upper := 7
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_bara_near_malak_6w",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_avad_count",
                { lower := 94
                  point := some 94
                  upper := 94
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_avad_near_divine_6w",
                { lower := 8
                  point := some 8
                  upper := 8
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_avad_near_malak_6w",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_malak_count",
                { lower := 136
                  point := some 136
                  upper := 136
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_yhwh_count",
                { lower := 333
                  point := some 333
                  upper := 333
                  unit := "eligible target words" })
            , ("dss_nonbiblical_extant_el_count",
                { lower := 698
                  point := some 698
                  upper := 698
                  unit := "eligible target words" }) ] } }

  , { id := "SRC.EMPM.DTUCPH.SAMARITAN_PENTATEUCH"
      title := "Lexeme and verb-stem counts in the Samaritan Pentateuch"
      payload := .empirical
        { citation := "M. Naaijer, C. C. Højgaard, S. Schorch and M. Ehrensvärd (2024), Research Data Journal for the Humanities and Social Sciences 9, 1-13. DT-UCPH Text-Fabric v7.5.0 (CC BY-NC 4.0)."
          identifier := "DOI:10.1163/24523666-bja10051 and DOI:10.5281/zenodo.7734632"
          studyDesign := "Count lex.tf entries and cross-tabulate the creation verb BR>[ against the qal and nif annotations in vs.tf. The release fixes the five-book coverage."
          sampleOrScope := "114,891 lexical entries in five Torah books. Chester Beatty 751 supplies the text through Deut 32:36 and Garizim 1 supplies its ending from 32:36b."
          quantitativeBounds :=
            [ ("sp_total_word_nodes",
                { lower := 114891
                  point := some 114891
                  upper := 114891
                  unit := "lexical word nodes" })
            , ("sp_torah_books_n",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "books" })
            , ("sp_yhwh_count",
                { lower := 1884
                  point := some 1884
                  upper := 1884
                  unit := "annotated word tokens" })
            , ("sp_elohim_count",
                { lower := 858
                  point := some 858
                  upper := 858
                  unit := "annotated word tokens" })
            , ("sp_bara_total_count",
                { lower := 14
                  point := some 14
                  upper := 14
                  unit := "annotated word tokens" })
            , ("sp_bara_qal_count",
                { lower := 9
                  point := some 9
                  upper := 9
                  unit := "annotated word tokens" })
            , ("sp_bara_niphal_count",
                { lower := 2
                  point := some 2
                  upper := 2
                  unit := "annotated word tokens" })
            , ("sp_malak_count",
                { lower := 45
                  point := some 45
                  upper := 45
                  unit := "annotated word tokens" }) ] } }

  , { id := "SRC.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS"
      title := "Shared Greek four-word sequences in early Christian writings"
      payload := .empirical
        { citation := "J. Tauber and S. Macdonald (2019), Open Apostolic Fathers v1.0 (CC BY-SA 4.0), cached revision a07f9207902d2a7a88aa3e7c8fb3671d7ef6f0ff. Comparison edition, MorphGNT SBLGNT v6.12."
          identifier := "DOI:10.5281/zenodo.2555673 and DOI:10.5281/zenodo.376200"
          studyDesign := "Normalize surface words by removing diacritics, folding case and final sigma. Sum four-gram type intersections over pairs and divide by the sum of the smaller type inventories. Against the SBLGNT divide by the source works' summed inventories. Count theos forms within four words of an Iesous or Christos form."
          sampleOrScope := "15 works, 63,220 normalized tokens, and 137,554 SBLGNT tokens. The seven Ignatian letters give 21 internal pairs. Their concatenation and six other works give 21 cross-group pairs. The Two Ways comparison uses the full Didache and Barnabas."
          quantitativeBounds :=
            [ ("af_works_n",
                { lower := 15
                  point := some 15
                  upper := 15
                  unit := "works" })
            , ("af_total_normalized_tokens",
                { lower := 63220
                  point := some 63220
                  upper := 63220
                  unit := "normalized Greek tokens" })
            , ("af_within_ignatius_21pairs_4gram_rate",
                { lower := 73 / 9872
                  point := some (73 / 9872)
                  upper := 73 / 9872
                  unit := "shared types / smaller inventories, summed across named pairs" })
            , ("af_cross_author_21pairs_4gram_rate",
                { lower := 297 / 72614
                  point := some (297 / 72614)
                  upper := 297 / 72614
                  unit := "shared types / smaller inventories, summed across named pairs" })
            , ("af_didache_barnabas_two_ways_4gram_rate",
                { lower := 133 / 2136
                  point := some (133 / 2136)
                  upper := 133 / 2136
                  unit := "shared types / smaller inventories, summed across named pairs" })
            , ("af_cross_author_excl_two_ways_4gram_rate",
                { lower := 82 / 35239
                  point := some (82 / 35239)
                  upper := 82 / 35239
                  unit := "shared types / smaller inventories, summed across named pairs" })
            , ("af_all15_vs_sblgnt_4gram_rate",
                { lower := 1099 / 61777
                  point := some (1099 / 61777)
                  upper := 1099 / 61777
                  unit := "shared types / source work inventories" })
            , ("af_ignatius7_vs_sblgnt_4gram_rate",
                { lower := 85 / 7708
                  point := some (85 / 7708)
                  upper := 85 / 7708
                  unit := "shared types / source work inventories" })
            , ("af_polycarp_vs_sblgnt_4gram_rate",
                { lower := 57 / 1123
                  point := some (57 / 1123)
                  upper := 57 / 1123
                  unit := "shared types / source work inventories" })
            , ("af_ignatius7_theos_near_iesous_christos_4w",
                { lower := 25
                  point := some 25
                  upper := 25
                  unit := "theos tokens with a matching neighbor" }) ] } }

  , { id := "SRC.EMPM.COMPTC.MARK_284_WITNESSES"
      title := "Agreement at selected variation units in Mark"
      payload := .empirical
        { citation := "P. Hyytiäinen, J. McCollum and T. J. Finney (2026), Digital Scholarship in the Humanities 41, 759-777. comp-tc-mark collation (CC BY 4.0), revision 013b2f0db69cf577f866c75c82f5a98cbb558dc2."
          identifier := "DOI:10.1093/llc/fqag031"
          studyDesign := "Compare reading codes pairwise in the ECM matrix at UBS5 variation units. Exclude blanks, NA and uncertain readings from each pair's denominator. For the median, exclude the editorial initial text (A) and retain rows comparable with A at 100 or more units."
          sampleOrScope := "284 labeled witness and reference rows, including A and the majority text (MT), across 148 units. The median uses 163 rows. P45 has 19 comparable positions with A and 18 with MT."
          quantitativeBounds :=
            [ ("mark_collation_witnesses_n",
                { lower := 284
                  point := some 284
                  upper := 284
                  unit := "collation rows" })
            , ("mark_ubs5_variation_units_n",
                { lower := 148
                  point := some 148
                  upper := 148
                  unit := "UBS5 variation units" })
            , ("mark_extant_ge100_witnesses_n",
                { lower := 163
                  point := some 163
                  upper := 163
                  unit := "rows with at least 100 comparable units" })
            , ("mark_03_vaticanus_vs_ausgangstext_ubs5",
                { lower := 59 / 74
                  point := some (59 / 74)
                  upper := 59 / 74
                  unit := "matching readings / jointly comparable units" })
            , ("mark_01_sinaiticus_vs_ausgangstext_ubs5",
                { lower := 21 / 29
                  point := some (21 / 29)
                  upper := 21 / 29
                  unit := "matching readings / jointly comparable units" })
            , ("mark_01_vs_03_ubs5_agreement",
                { lower := 103 / 145
                  point := some (103 / 145)
                  upper := 103 / 145
                  unit := "matching readings / jointly comparable units" })
            , ("mark_majority_text_vs_ausgangstext_ubs5",
                { lower := 65 / 141
                  point := some (65 / 141)
                  upper := 65 / 141
                  unit := "matching readings / jointly comparable units" })
            , ("mark_02_alexandrinus_vs_ausgangstext_ubs5",
                { lower := 36 / 73
                  point := some (36 / 73)
                  upper := 36 / 73
                  unit := "matching readings / jointly comparable units" })
            , ("mark_05_bezae_vs_ausgangstext_ubs5",
                { lower := 45 / 137
                  point := some (45 / 137)
                  upper := 45 / 137
                  unit := "matching readings / jointly comparable units" })
            , ("mark_p45_vs_ausgangstext_ubs5_extant19",
                { lower := 6 / 19
                  point := some (6 / 19)
                  upper := 6 / 19
                  unit := "matching readings / jointly comparable units" })
            , ("mark_p45_vs_majority_text_ubs5_extant18",
                { lower := 1 / 6
                  point := some (1 / 6)
                  upper := 1 / 6
                  unit := "matching readings / jointly comparable units" })
            , ("mark_extant_ge100_median_vs_ausgangstext",
                { lower := 64 / 145
                  point := some (64 / 145)
                  upper := 64 / 145
                  unit := "median share of matching readings across eligible rows" }) ] } }

  , { id := "SRC.EMPM.PARK.NOMINA_SACRA.2025"
      title := "Contraction of personal names in four early Greek codices"
      payload := .empirical
        { citation := "S. M. Park (2025), Journal of Historical Sociolinguistics 11(1), 131-171."
          identifier := "DOI:10.1515/jhsl-2023-0050"
          studyDesign := "Tabulate visible contracted and eligible spellings of Iesous and Christos by manuscript. Pool token counts across the four codices."
          sampleOrScope := "P45, P46, P66 and P75 supply the four-codex token totals within a broader study of 170 manuscripts. P52 contributes zero observed name tokens to this comparison."
          quantitativeBounds :=
            [ ("broader_manuscripts_n",
                { lower := 170
                  point := some 170
                  upper := 170
                  unit := "manuscripts" })
            , ("token_sample_codices_n",
                { lower := 4
                  point := some 4
                  upper := 4
                  unit := "codices" })
            , ("iesous_contraction_share",
                { lower := 607 / 607
                  point := some (607 / 607)
                  upper := 607 / 607
                  unit := "contracted / eligible Iesous tokens" })
            , ("christos_contraction_share",
                { lower := 329 / 329
                  point := some (329 / 329)
                  upper := 329 / 329
                  unit := "contracted / eligible Christos tokens" })
            , ("p52_observed_name_tokens",
                { lower := 0
                  point := some 0
                  upper := 0
                  unit := "observed name tokens" }) ] } }

  , { id := "SRC.EMPM.TOV.QUMRAN_CENSUS.2012"
      title := "Textual affiliations of classifiable Qumran manuscripts"
      payload := .empirical
        { citation := "E. Tov (2012), third revised edition, Fortress, pp. 108-109. Alternate Torah classification, pp. 58-59. Tov (2014), Open Theology 1, 89-96, reports the site census."
          identifier := "ISBN:9780800696641 (2012 classification), Tov (2014), p. 91 (census)"
          studyDesign := "Classify informative manuscripts by textual affinity. Sum Torah and other manuscripts within the 2012 taxonomy and retain the alternative classification separately. The site inventory also includes fragments too short to classify."
          sampleOrScope := "46 classifiable Torah manuscripts and 75 other manuscripts. Tov counts 210 to 212 Hebrew or Aramaic biblical scrolls at Qumran and 25 at other Judean Desert sites."
          quantitativeBounds :=
            [ ("torah_mt_like_share",
                { lower := 22 / 46
                  point := some (22 / 46)
                  upper := 22 / 46
                  unit := "MT-like / classifiable Torah manuscripts" })
            , ("other_mt_like_share",
                { lower := 33 / 75
                  point := some (33 / 75)
                  upper := 33 / 75
                  unit := "MT-like / other classifiable manuscripts" })
            , ("mt_like_share",
                { lower := 55 / 121
                  point := some (55 / 121)
                  upper := 55 / 121
                  unit := "share of classifiable manuscripts" })
            , ("pre_samaritan_share",
                { lower := 5 / 121
                  point := some (5 / 121)
                  upper := 5 / 121
                  unit := "share of classifiable manuscripts" })
            , ("lxx_related_share",
                { lower := 6 / 121
                  point := some (6 / 121)
                  upper := 6 / 121
                  unit := "share of classifiable manuscripts" })
            , ("non_aligned_share",
                { lower := 55 / 121
                  point := some (55 / 121)
                  upper := 55 / 121
                  unit := "share of classifiable manuscripts" })
            , ("alternative_mt_like_share",
                { lower := 57 / 121
                  point := some (57 / 121)
                  upper := 57 / 121
                  unit := "share of the same classifiable manuscripts" })
            , ("qumran_biblical_scrolls",
                { lower := 210
                  point := some 210
                  upper := 212
                  unit := "scrolls, inventory range, point marks lower endpoint" })
            , ("other_desert_scrolls_n",
                { lower := 25
                  point := some 25
                  upper := 25
                  unit := "scrolls" }) ] } }

  , { id := "SRC.EMPM.ABAKUKS.SYNOPTIC.2012"
      title := "Verbal agreement with Mark in Farmer's alignment"
      payload := .empirical
        { citation := "A. Abakuks (2012), Journal of the Royal Statistical Society, Series A 175, 959-975, analysis of Farmer's 1969 alignment."
          identifier := "DOI:10.1111/j.1467-985X.2011.01026.x"
          studyDesign := "Assign each aligned Markan word to one of four mutually exclusive categories by agreement with Matthew and Luke. The alignment runs through Mark 16:8."
          sampleOrScope := "11,078 words of NA25 Mark in 103 pericopes compared with the two parallel accounts."
          quantitativeBounds :=
            [ ("mark_aligned_words_n",
                { lower := 11078
                  point := some 11078
                  upper := 11078
                  unit := "Markan word positions" })
            , ("neither_share",
                { lower := 5243 / 11078
                  point := some (5243 / 11078)
                  upper := 5243 / 11078
                  unit := "share of aligned Markan words" })
            , ("matthew_only_share",
                { lower := 2778 / 11078
                  point := some (2778 / 11078)
                  upper := 2778 / 11078
                  unit := "share of aligned Markan words" })
            , ("luke_only_share",
                { lower := 1119 / 11078
                  point := some (1119 / 11078)
                  upper := 1119 / 11078
                  unit := "share of aligned Markan words" })
            , ("both_share",
                { lower := 1938 / 11078
                  point := some (1938 / 11078)
                  upper := 1938 / 11078
                  unit := "share of aligned Markan words" }) ] } }

  , { id := "SRC.EMPM.WERNER.NTVMR_COVERAGE.2024"
      title := "Coverage of transcribed pages in the NTVMR"
      payload := .empirical
        { citation := "C. Werner, Z. Shoukry, S. Al-Suadi and F. Krüger (2024), SemDH, CEUR Workshop Proceedings 3724, paper 6, with archived biblical-name corpus."
          identifier := "DOI:10.5281/zenodo.10816647"
          studyDesign := "Query the NTVMR page inventory and count transcribed pages by manuscript class. Record the name inventory separately."
          sampleOrScope := "March 2024 snapshot with 2,149,278 pages overall, including 1,351 papyrus pages and 802,998 lectionary pages. The corpus tracks 319 biblical names."
          quantitativeBounds :=
            [ ("all_pages_transcribed_share",
                { lower := 56315 / 2149278
                  point := some (56315 / 2149278)
                  upper := 56315 / 2149278
                  unit := "transcribed / listed pages" })
            , ("papyrus_pages_transcribed_share",
                { lower := 1290 / 1351
                  point := some (1290 / 1351)
                  upper := 1290 / 1351
                  unit := "transcribed / listed papyrus pages" })
            , ("lectionary_pages_transcribed_share",
                { lower := 3315 / 802998
                  point := some (3315 / 802998)
                  upper := 3315 / 802998
                  unit := "transcribed / listed lectionary pages" })
            , ("biblical_names_n",
                { lower := 319
                  point := some 319
                  upper := 319
                  unit := "distinct names" }) ] } }

  , { id := "SRC.EMPM.ECM_REVELATION.2024"
      title := "Editorial decisions in the ECM Revelation edition"
      payload := .empirical
        { citation := "M. Karrer et al., eds. (2024), ECM VI, Revelation, Teil 1, Deutsche Bibelgesellschaft."
          identifier := "ISBN:978-3-438-05619-1"
          studyDesign := "Count the edition's selected manuscripts, its new initial readings relative to NA28 and its split guiding lines. A split line retains competing initial readings."
          sampleOrScope := "The 2024 critical edition of Revelation. Manuscripts, changes from NA28 and sites with split guiding lines have separate counting units."
          quantitativeBounds :=
            [ ("selected_manuscripts_n",
                { lower := 110
                  point := some 110
                  upper := 110
                  unit := "selected manuscripts" })
            , ("new_initial_readings_n",
                { lower := 84
                  point := some 84
                  upper := 84
                  unit := "new initial readings relative to NA28" })
            , ("split_guiding_lines_n",
                { lower := 106
                  point := some 106
                  upper := 106
                  unit := "split guiding lines" }) ] } }

  , { id := "SRC.EMPM.POPOVIC.DSS_RADIOCARBON.2025"
      title := "Radiocarbon and handwriting dates for Judean Desert manuscripts"
      payload := .empirical
        { citation := "M. Popović et al. (2025), PLOS ONE 20, e0323185."
          identifier := "DOI:10.1371/journal.pone.0323185"
          studyDesign := "Calibrate radiocarbon dates on manuscript material and train a handwriting-based dating model on selected dated manuscripts. The date span for 4Q114 uses negative years for BCE, ordered from earlier to later."
          sampleOrScope := "27 valid radiocarbon dates, 24 primary training manuscripts and 135 unseen manuscripts scored by the model. The calibrated two-sigma span refers to the Daniel manuscript 4Q114."
          quantitativeBounds :=
            [ ("valid_radiocarbon_dates_n",
                { lower := 27
                  point := some 27
                  upper := 27
                  unit := "radiocarbon dates" })
            , ("training_manuscripts_n",
                { lower := 24
                  point := some 24
                  upper := 24
                  unit := "primary training manuscripts" })
            , ("unseen_manuscripts_n",
                { lower := 135
                  point := some 135
                  upper := 135
                  unit := "model-scored manuscripts" })
            , ("daniel_4q114_calibrated_date",
                { lower := -230
                  point := some (-230)
                  upper := -160
                  unit := "signed calendar years (BCE negative), two-sigma range, point marks lower endpoint" }) ] } }

  , { id := "SRC.EMPM.FRANKFURT.SILVER_AMULET.2024"
      title := "A dated silver inscription from Nida grave 134"
      payload := .empirical
        { citation := "Stadt Frankfurt am Main and Archäologisches Museum Frankfurt (11 December 2024), official Nida grave 134 release and transcription by Markus Scholz."
          identifier := "Archäologisches Museum Frankfurt, Nida grave 134, release 2024-12-11"
          studyDesign := "Date the burial from associated grave goods and read the inscription on the rolled silver sheet. The transcription identifies an invocation of Jesus Christ and an echo of Phil 2."
          sampleOrScope := "One silver amulet in a single burial at Nida. The inscribed text has 18 lines and the archaeological context dates to 230 to 260 CE."
          quantitativeBounds :=
            [ ("excavated_amulets_n",
                { lower := 1
                  point := some 1
                  upper := 1
                  unit := "amulets" })
            , ("inscription_lines_n",
                { lower := 18
                  point := some 18
                  upper := 18
                  unit := "inscribed lines" })
            , ("burial_date_ce",
                { lower := 230
                  point := some 230
                  upper := 260
                  unit := "calendar years CE, archaeological range, point marks lower endpoint" }) ] } }

  , { id := "SRC.EMPM.FAQIH.QAMAR_QURAN.2026"
      title := "Agreement between two Qur'anic annotation systems"
      payload := .empirical
        { citation := "S. Faqihi, K. Bouzoubaa, R. Tajmout and D. Namly (2026), AbjadNLP, Association for Computational Linguistics, 301-312, Table 4."
          identifier := "DOI:10.18653/v1/2026.abjadnlp-1.38"
          studyDesign := "Compare QAC with QAMAR on a restricted aligned sample after conversion of Uthmani forms to Modern Standard Arabic. Score part-of-speech matches and strict lemma matches separately."
          sampleOrScope := "77,881 Uthmani words, 78,252 converted words and a restricted comparison of 24,202 words. Agreement rates retain published decimal precision."
          quantitativeBounds :=
            [ ("uthmani_words_n",
                { lower := 77881
                  point := some 77881
                  upper := 77881
                  unit := "Uthmani words" })
            , ("msa_words_n",
                { lower := 78252
                  point := some 78252
                  upper := 78252
                  unit := "converted MSA words" })
            , ("comparison_words_n",
                { lower := 24202
                  point := some 24202
                  upper := 24202
                  unit := "words in restricted comparison" })
            , ("qac_qamar_pos_agreement",
                { lower := 9464 / 10000
                  point := some (9464 / 10000)
                  upper := 9464 / 10000
                  unit := "share agreeing on part of speech" })
            , ("qac_qamar_strict_lemma_agreement",
                { lower := 4581 / 10000
                  point := some (4581 / 10000)
                  upper := 4581 / 10000
                  unit := "share agreeing under strict lemma matching" }) ] } }

  , { id := "SRC.EMPM.TOHOKU.DERGE_TIBETAN.2026"
      title := "Numbered positions in the Derge Tibetan catalogue"
      payload := .empirical
        { citation := "Tohoku University Library, S. Katō and R. Kikuya (20 April 2026), Derge edition and canonical catalogue release."
          identifier := "JSPS:23HP7001, Tohoku University Library, 2026-04-20"
          studyDesign := "Count inclusive catalogue positions by division. The Madhyamaka sequence is a subset of the Tengyur."
          sampleOrScope := "Kangyur positions 1 to 1108, Tengyur 1109 to 4569, and the Madhyamaka section 3825 to 3980, in the Derge edition."
          quantitativeBounds :=
            [ ("kangyur_positions_n",
                { lower := 1108
                  point := some 1108
                  upper := 1108
                  unit := "catalogue positions" })
            , ("kangyur_catalogue_range",
                { lower := 1
                  point := some 1
                  upper := 1108
                  unit := "catalogue numbers, inclusive, point marks lower endpoint" })
            , ("tengyur_positions_n",
                { lower := 3461
                  point := some 3461
                  upper := 3461
                  unit := "catalogue positions" })
            , ("tengyur_catalogue_range",
                { lower := 1109
                  point := some 1109
                  upper := 4569
                  unit := "catalogue numbers, inclusive, point marks lower endpoint" })
            , ("madhyamaka_positions_n",
                { lower := 156
                  point := some 156
                  upper := 156
                  unit := "catalogue positions" })
            , ("madhyamaka_catalogue_range",
                { lower := 3825
                  point := some 3825
                  upper := 3980
                  unit := "catalogue numbers, inclusive, point marks lower endpoint" }) ] } }

  , { id := "SRC.EMPM.KESSLER.WMH_TRAUMA.2017"
      title := "Trauma exposure and PTSD risk per event in the WMH surveys"
      payload := .empirical
        { citation := "R. C. Kessler et al. (2017), European Journal of Psychotraumatology 8, 1353383, Tables 2 and 3."
          identifier := "DOI:10.1080/20008198.2017.1353383"
          studyDesign := "Weight retrospective household interviews and the selection of worst and randomly sampled events. Estimate lifetime exposure per person and conditional PTSD risk per traumatic event."
          sampleOrScope := "68,894 Part II respondents in 26 surveys across 24 countries. Participants overlap Koenen's WMH cohort. Repeated events can enter the event denominator for a single person."
          quantitativeBounds :=
            [ ("part_ii_respondents_n",
                { lower := 68894
                  point := some 68894
                  upper := 68894
                  unit := "respondents" })
            , ("surveys_n",
                { lower := 26
                  point := some 26
                  upper := 26
                  unit := "surveys" })
            , ("countries_n",
                { lower := 24
                  point := some 24
                  upper := 24
                  unit := "countries" })
            , ("lifetime_trauma_exposure",
                { lower := 704 / 1000
                  point := some (704 / 1000)
                  upper := 704 / 1000
                  unit := "proportion of respondents" })
            , ("ptsd_risk_per_trauma",
                { lower := 40 / 1000
                  point := some (40 / 1000)
                  upper := 40 / 1000
                  unit := "proportion of traumatic events" })
            , ("ptsd_risk_per_rape",
                { lower := 190 / 1000
                  point := some (190 / 1000)
                  upper := 190 / 1000
                  unit := "proportion of rape events" })
            , ("ptsd_risk_per_partner_physical_abuse",
                { lower := 117 / 1000
                  point := some (117 / 1000)
                  upper := 117 / 1000
                  unit := "proportion of partner physical abuse events" }) ] } }

  , { id := "SRC.EMPM.KOENEN.WMH_PTSD.2017"
      title := "Person-level PTSD prevalence and treatment seeking in WMH"
      payload := .empirical
        { citation := "K. C. Koenen et al. (2017), Psychological Medicine 47, 2260-2274."
          identifier := "DOI:10.1017/S0033291717000708"
          studyDesign := "Use weighted diagnostic interviews to estimate lifetime DSM-IV PTSD among all respondents and trauma-exposed respondents. Compare past-year treatment seeking among 12-month PTSD cases across country income groups."
          sampleOrScope := "71,083 people in 26 surveys across 24 countries. The WHO World Mental Health surveys overlap Kessler's sample. The prevalence denominator is people."
          quantitativeBounds :=
            [ ("respondents_n",
                { lower := 71083
                  point := some 71083
                  upper := 71083
                  unit := "respondents" })
            , ("surveys_n",
                { lower := 26
                  point := some 26
                  upper := 26
                  unit := "surveys" })
            , ("countries_n",
                { lower := 24
                  point := some 24
                  upper := 24
                  unit := "countries" })
            , ("lifetime_ptsd_all",
                { lower := 39 / 1000
                  point := some (39 / 1000)
                  upper := 39 / 1000
                  unit := "proportion of all respondents" })
            , ("lifetime_ptsd_trauma_exposed",
                { lower := 56 / 1000
                  point := some (56 / 1000)
                  upper := 56 / 1000
                  unit := "proportion of trauma-exposed respondents" })
            , ("treatment_seeking_high_income",
                { lower := 535 / 1000
                  point := some (535 / 1000)
                  upper := 535 / 1000
                  unit := "proportion of 12-month PTSD cases in high-income countries" })
            , ("treatment_seeking_low_income",
                { lower := 228 / 1000
                  point := some (228 / 1000)
                  upper := 228 / 1000
                  unit := "proportion of 12-month PTSD cases in low and lower-middle income countries" }) ] } }

  , { id := "SRC.EMPM.MORINA.PTSD_REMISSION.2014"
      title := "Remission among adults with baseline PTSD"
      payload := .empirical
        { citation := "N. Morina, J. M. Wicherts, J. Lobbrecht and S. Priebe (2014), Clinical Psychology Review 34, 249-255."
          identifier := "DOI:10.1016/j.cpr.2014.03.002"
          studyDesign := "Review longitudinal cohorts without specific PTSD treatment. Estimate the share of baseline cases below the diagnostic threshold at follow-up. The endpoints are the lowest and highest study rates around the reported mean."
          sampleOrScope := "42 studies with 81,642 total participants, including people without baseline PTSD. Studies required at least 10 months of follow-up. The mean observation period was 40 months."
          quantitativeBounds :=
            [ ("studies_n",
                { lower := 42
                  point := some 42
                  upper := 42
                  unit := "studies" })
            , ("cohort_participants_n",
                { lower := 81642
                  point := some 81642
                  upper := 81642
                  unit := "all cohort participants" })
            , ("minimum_followup_months",
                { lower := 10
                  point := some 10
                  upper := 10
                  unit := "months, eligibility minimum" })
            , ("mean_followup_months",
                { lower := 40
                  point := some 40
                  upper := 40
                  unit := "months" })
            , ("remission_share",
                { lower := 80 / 1000
                  point := some (440 / 1000)
                  upper := 890 / 1000
                  unit := "proportion of baseline PTSD cases, study range and reported mean" }) ] } }

  , { id := "SRC.EMPM.FULHAM.RESTORATIVE.2023"
      title := "Repeat offending and victim satisfaction after restorative justice"
      payload := .empirical
        { citation := "L. Fulham, J. Blais, T. Rugge and E. A. Schultheis (online 2023, issue 2025), Criminology & Criminal Justice 25, 1486-1512, Tables 2 and 5."
          identifier := "DOI:10.1177/17488958231215228"
          studyDesign := "Use random-effects meta-analysis for general and violent recidivism odds ratios and for victim satisfaction as a standardized mean difference. Use the general-recidivism lower bound of 0.72 from Table 2. The prose gives 0.73."
          sampleOrScope := "27 studies, 34 samples, six countries. General recidivism uses k = 28, N = 22,233. Violent recidivism uses k = 6, N = 1,160. Victim satisfaction uses k = 7, N = 1,087."
          quantitativeBounds :=
            [ ("studies_n",
                { lower := 27
                  point := some 27
                  upper := 27
                  unit := "studies" })
            , ("samples_n",
                { lower := 34
                  point := some 34
                  upper := 34
                  unit := "unique samples" })
            , ("countries_n",
                { lower := 6
                  point := some 6
                  upper := 6
                  unit := "countries" })
            , ("general_recidivism_k",
                { lower := 28
                  point := some 28
                  upper := 28
                  unit := "contributing samples" })
            , ("general_recidivism_n",
                { lower := 22233
                  point := some 22233
                  upper := 22233
                  unit := "participants" })
            , ("general_recidivism_or",
                { lower := 72 / 100
                  point := some (83 / 100)
                  upper := 95 / 100
                  unit := "odds ratio, 95% CI" })
            , ("violent_recidivism_k",
                { lower := 6
                  point := some 6
                  upper := 6
                  unit := "contributing samples" })
            , ("violent_recidivism_n",
                { lower := 1160
                  point := some 1160
                  upper := 1160
                  unit := "participants" })
            , ("violent_recidivism_or",
                { lower := 56 / 100
                  point := some (88 / 100)
                  upper := 138 / 100
                  unit := "odds ratio, 95% CI" })
            , ("victim_satisfaction_k",
                { lower := 7
                  point := some 7
                  upper := 7
                  unit := "contributing samples" })
            , ("victim_satisfaction_n",
                { lower := 1087
                  point := some 1087
                  upper := 1087
                  unit := "participants" })
            , ("victim_satisfaction_d",
                { lower := 39 / 100
                  point := some (64 / 100)
                  upper := 88 / 100
                  unit := "standardized mean difference d, 95% CI" }) ] } }

  , { id := "SRC.EMPM.HO.REACH_FORGIVENESS.2024"
      title := "Short-term unforgiveness after the REACH workbook"
      payload := .empirical
        { citation := "M. Y. Ho et al. (2024), BMJ Public Health 2, e000072."
          identifier := "DOI:10.1136/bmjph-2023-000072"
          studyDesign := "Randomize immediate versus delayed access to a self-directed forgiveness workbook and compare self-reported unforgiveness at two weeks."
          sampleOrScope := "4,598 participants analyzed at six sites in Colombia, Hong Kong, Indonesia, South Africa and Ukraine."
          quantitativeBounds :=
            [ ("analyzed_participants_n",
                { lower := 4598
                  point := some 4598
                  upper := 4598
                  unit := "participants" })
            , ("sites_n",
                { lower := 6
                  point := some 6
                  upper := 6
                  unit := "sites" })
            , ("country_settings_n",
                { lower := 5
                  point := some 5
                  upper := 5
                  unit := "country settings" })
            , ("followup_weeks",
                { lower := 2
                  point := some 2
                  upper := 2
                  unit := "weeks" })
            , ("unforgiveness_smd",
                { lower := -58 / 100
                  point := some (-53 / 100)
                  upper := -47 / 100
                  unit := "standardized mean difference, 95% CI" }) ] } }

  , { id := "SRC.EMPM.BASKIN_ENRIGHT.FORGIVENESS.2004"
      title := "Decision-only and process-based forgiveness interventions"
      payload := .empirical
        { citation := "T. W. Baskin and R. D. Enright (2004), Journal of Counseling & Development 82, 79-90, Table 3."
          identifier := "DOI:10.1002/j.1556-6678.2004.tb00288.x"
          studyDesign := "Meta-analyze standardized forgiveness differences by intervention format. Keep process-based group and individual estimates separate from the decision-only subgroup."
          sampleOrScope := "Nine studies, 330 participants. Decision-only included four studies and 188 participants, process groups three and 120, and individual process work two and 22."
          quantitativeBounds :=
            [ ("studies_n",
                { lower := 9
                  point := some 9
                  upper := 9
                  unit := "studies" })
            , ("participants_n",
                { lower := 330
                  point := some 330
                  upper := 330
                  unit := "participants" })
            , ("group_process_d",
                { lower := 43 / 100
                  point := some (82 / 100)
                  upper := 121 / 100
                  unit := "standardized mean difference d, 95% CI" })
            , ("individual_process_d",
                { lower := 68 / 100
                  point := some (166 / 100)
                  upper := 264 / 100
                  unit := "standardized mean difference d, 95% CI" })
            , ("decision_only_d",
                { lower := -24 / 100
                  point := some (-4 / 100)
                  upper := 16 / 100
                  unit := "standardized mean difference d, 95% CI" }) ] } }

  , { id := "SRC.EMPM.COWDEN.GFS_SUFFERING.2026"
      title := "Suffering and subsequent secure flourishing"
      payload := .empirical
        { citation := "R. G. Cowden et al. (2026), Communications Medicine 6, 537, Global Flourishing Study."
          identifier := "DOI:10.1038/s43856-026-01693-5"
          studyDesign := "Relate baseline suffering to later outcomes and pool country-level estimates. Contrast two adjustment sets for the same secure-flourishing outcome. Model 2 includes prior outcome controls."
          sampleOrScope := "207,919 baseline respondents and 128,868 at wave two across 22 countries and one territory. Secure flourishing is one of 56 prespecified outcomes."
          quantitativeBounds :=
            [ ("baseline_respondents_n",
                { lower := 207919
                  point := some 207919
                  upper := 207919
                  unit := "respondents" })
            , ("wave_two_respondents_n",
                { lower := 128868
                  point := some 128868
                  upper := 128868
                  unit := "respondents" })
            , ("countries_n",
                { lower := 22
                  point := some 22
                  upper := 22
                  unit := "countries" })
            , ("territories_n",
                { lower := 1
                  point := some 1
                  upper := 1
                  unit := "territories" })
            , ("model_one_secure_flourishing_beta",
                { lower := -25 / 100
                  point := some (-22 / 100)
                  upper := -18 / 100
                  unit := "standardized regression coefficient, 95% CI" })
            , ("model_two_secure_flourishing_beta",
                { lower := -4 / 100
                  point := some (-3 / 100)
                  upper := -2 / 100
                  unit := "standardized regression coefficient, 95% CI" }) ] } }

  , { id := "SRC.EMPM.FALK.SWEDEN_VIOLENCE.2014"
      title := "Concentration of violent convictions in Sweden"
      payload := .empirical
        { citation := "Ö. Falk et al. (2014), Social Psychiatry and Psychiatric Epidemiology 49, 559-571."
          identifier := "DOI:10.1007/s00127-013-0783-y"
          studyDesign := "Link national registers, classify persistent offenders by at least three violent convictions and count the violent convictions attributable to that retrospectively defined group."
          sampleOrScope := "2,393,765 Swedish cohort members. Of these, 24,342 met the persistence definition. Recorded convictions cover 1973 to 2004."
          quantitativeBounds :=
            [ ("cohort_n",
                { lower := 2393765
                  point := some 2393765
                  upper := 2393765
                  unit := "people" })
            , ("persistent_group_n",
                { lower := 24342
                  point := some 24342
                  upper := 24342
                  unit := "people with at least three violent convictions" })
            , ("persistent_group_share",
                { lower := 10 / 1000
                  point := some (10 / 1000)
                  upper := 10 / 1000
                  unit := "share of cohort, published rounding" })
            , ("violent_convictions_share",
                { lower := 632 / 1000
                  point := some (632 / 1000)
                  upper := 632 / 1000
                  unit := "share of violent convictions, published rounding" }) ] } }

  , { id := "SRC.EMPM.FARRINGTON.CSDD_61.2013"
      title := "Conviction trajectories in the Cambridge longitudinal cohort"
      payload := .empirical
        { citation := "D. P. Farrington et al. (2006), Home Office Research Study 299, Table 3.4. G. C. M. Skinner et al. (2020), Journal of the Royal Society of Medicine 113. Farrington, Jolliffe and Coid (2021), Journal of Developmental and Life-Course Criminology 7, 278-291."
          identifier := "HORS 299, DOI:10.1177/0141076820905319 and DOI:10.1007/s40865-021-00162-y"
          studyDesign := "Link convictions across successive follow-ups of the same boys. The age-50 chronic group had at least ten recorded offenses. The age-61 persistence category uses convictions in both earlier and later life."
          sampleOrScope := "411 London boys recruited at ages eight to nine. There were 409 at risk to age 50 and 392 to age 61. The three reports reuse one cohort."
          quantitativeBounds :=
            [ ("cohort_n",
                { lower := 411
                  point := some 411
                  upper := 411
                  unit := "boys enrolled" })
            , ("latest_age_years",
                { lower := 61
                  point := some 61
                  upper := 61
                  unit := "years of age" })
            , ("chronic_age50_share",
                { lower := 28 / 409
                  point := some (28 / 409)
                  upper := 28 / 409
                  unit := "share of age-50 risk set" })
            , ("offenses_by_chronic_group_share",
                { lower := 417 / 808
                  point := some (417 / 808)
                  upper := 417 / 808
                  unit := "share of recorded offenses by age 50" })
            , ("life_course_persistent_age61_share",
                { lower := 54 / 392
                  point := some (54 / 392)
                  upper := 54 / 392
                  unit := "share of age-61 risk set" })
            , ("ever_convicted_age61_share",
                { lower := 172 / 392
                  point := some (172 / 392)
                  upper := 172 / 392
                  unit := "share of age-61 risk set" }) ] } }

  , { id := "SRC.EMPM.DUROSE.BJS_RECIDIVISM.2021"
      title := "Cumulative rearrest after release in 34 US states"
      payload := .empirical
        { citation := "M. R. Durose and L. Antenangeli (2021), US Bureau of Justice Statistics, 2012 prisoner release cohort, five-year follow-up."
          identifier := "NCJ 255947"
          studyDesign := "Link arrest records to a weighted sample of people released in 2012. Measure whether a person had any rearrest from release through each cumulative horizon."
          sampleOrScope := "Releases in 34 states representing about 408,300 people. Approximately 96,300 were sampled and 92,100 linked. Follow-up extends through 2017."
          quantitativeBounds :=
            [ ("states_n",
                { lower := 34
                  point := some 34
                  upper := 34
                  unit := "US states" })
            , ("releases_represented",
                { lower := 408300
                  point := some 408300
                  upper := 408300
                  unit := "weighted releases, rounded" })
            , ("rearrest_year_one",
                { lower := 368 / 1000
                  point := some (368 / 1000)
                  upper := 368 / 1000
                  unit := "cumulative proportion rearrested" })
            , ("rearrest_year_three",
                { lower := 615 / 1000
                  point := some (615 / 1000)
                  upper := 615 / 1000
                  unit := "cumulative proportion rearrested" })
            , ("rearrest_year_five",
                { lower := 708 / 1000
                  point := some (708 / 1000)
                  upper := 708 / 1000
                  unit := "cumulative proportion rearrested" }) ] } }

  , { id := "SRC.EMPM.BUYALSKAYA.HABITS_ML.2023"
      title := "Modeled formation times for gym attendance and handwashing"
      payload := .empirical
        { citation := "A. Buyalskaya et al. (2023), Proceedings of the National Academy of Sciences 120, e2216115120."
          identifier := "DOI:10.1073/pnas.2216115120"
          studyDesign := "Fit behavioral prediction models to electronic attendance and hand-hygiene records. Compare reported stratum medians for when the recorded behavior becomes predictable from context."
          sampleOrScope := "30,110 gym members and 3,124 hospital workers. Gym follow-up uses calendar months and hospital exposure uses work shifts."
          quantitativeBounds :=
            [ ("gym_members_n",
                { lower := 30110
                  point := some 30110
                  upper := 30110
                  unit := "gym members" })
            , ("hospital_workers_n",
                { lower := 3124
                  point := some 3124
                  upper := 3124
                  unit := "hospital workers" })
            , ("gym_median_formation_months",
                { lower := 4
                  point := some 4
                  upper := 7
                  unit := "months, range of stratum medians, point marks lower endpoint" })
            , ("hospital_median_formation_shifts",
                { lower := 9
                  point := some 9
                  upper := 10
                  unit := "work shifts, range of stratum medians, point marks lower endpoint" }) ] } }

  , { id := "SRC.EMPM.SINGH.HABITS_META.2024"
      title := "Strength and timing of health-behavior habits"
      payload := .empirical
        { citation := "B. Singh, A. Murphy, C. Maher and A. E. Smith (2024), Healthcare 12, 2488."
          identifier := "DOI:10.3390/healthcare12232488"
          studyDesign := "Review health-habit studies. Pool within-condition pre/post changes in strength from 12 studies with 19 conditions. Keep ranges of reported medians, means and individual times separate."
          sampleOrScope := "20 studies with 2,601 participants. Four studies estimated formation time. The review includes the Lally cohort."
          quantitativeBounds :=
            [ ("studies_n",
                { lower := 20
                  point := some 20
                  upper := 20
                  unit := "studies" })
            , ("participants_n",
                { lower := 2601
                  point := some 2601
                  upper := 2601
                  unit := "participants" })
            , ("pre_post_habit_strength_smd",
                { lower := 49 / 100
                  point := some (69 / 100)
                  upper := 88 / 100
                  unit := "standardized mean difference, 95% CI" })
            , ("formation_median_days",
                { lower := 59
                  point := some 59
                  upper := 66
                  unit := "days, range of study medians, point marks lower endpoint" })
            , ("formation_mean_days",
                { lower := 106
                  point := some 106
                  upper := 154
                  unit := "days, range of study means, point marks lower endpoint" })
            , ("formation_individual_days",
                { lower := 4
                  point := some 4
                  upper := 335
                  unit := "days, range of individual estimates, point marks lower endpoint" }) ] } }

  , { id := "SRC.EMPM.ELOVAINIO_FOSTER.UKBIOBANK_ISO.2023"
      title := "Social isolation and all-cause mortality in UK Biobank"
      payload := .empirical
        { citation := "M. Elovainio et al. (2017), Lancet Public Health 2, e260-e266. H. M. E. Foster et al. (2023), BMC Medicine 21, 384."
          identifier := "DOI:10.1016/S2468-2667(17)30075-0 and DOI:10.1186/s12916-023-03055-7"
          studyDesign := "Compare minimally and fully adjusted hazard models for isolation in Elovainio. Foster compares living alone with no visits against living with others and receiving daily visits."
          sampleOrScope := "Overlapping UK Biobank volunteer cohorts include 466,901 in Elovainio and 458,146 complete cases in Foster. These analytic samples share participants and have different exposure definitions."
          quantitativeBounds :=
            [ ("elovainio_participants_n",
                { lower := 466901
                  point := some 466901
                  upper := 466901
                  unit := "participants" })
            , ("elovainio_min_adjusted_hr",
                { lower := 165 / 100
                  point := some (173 / 100)
                  upper := 182 / 100
                  unit := "all-cause mortality hazard ratio, 95% CI" })
            , ("elovainio_full_adjusted_hr",
                { lower := 120 / 100
                  point := some (126 / 100)
                  upper := 133 / 100
                  unit := "all-cause mortality hazard ratio, 95% CI" })
            , ("foster_participants_n",
                { lower := 458146
                  point := some 458146
                  upper := 458146
                  unit := "participants" })
            , ("foster_alone_never_visited_hr",
                { lower := 161 / 100
                  point := some (177 / 100)
                  upper := 195 / 100
                  unit := "all-cause mortality hazard ratio, 95% CI" }) ] } }

  , { id := "SRC.EMPM.GINGES_FALK.NONFUNGIBLE_PREFS.2018"
      title := "Sacred tradeoffs and variation in economic preferences"
      payload := .empirical
        { citation := "J. Ginges et al. (2007), Proceedings of the National Academy of Sciences 104, 7357-7360. A. Falk et al. (2018), Quarterly Journal of Economics 133, 1645-1692, Global Preferences Survey."
          identifier := "DOI:10.1073/pnas.0701768104 and DOI:10.1093/qje/qjy013"
          studyDesign := "Ginges elicits refusal of specified material tradeoffs in three field surveys. Falk measures preferences using survey tasks validated against experiments and partitions variation across and within countries."
          sampleOrScope := "Ginges surveyed 601 Israeli settlers, 535 Palestinian refugees and 719 Palestinian students (1,855 total). The Global Preferences Survey covers 80,337 respondents in 76 countries."
          quantitativeBounds :=
            [ ("ginges_participants_n",
                { lower := 1855
                  point := some 1855
                  upper := 1855
                  unit := "respondents" })
            , ("settlers_land_tradeoff_refusal",
                { lower := 46 / 100
                  point := some (46 / 100)
                  upper := 46 / 100
                  unit := "share of settler respondents" })
            , ("students_two_values_sacred",
                { lower := 54 / 100
                  point := some (54 / 100)
                  upper := 54 / 100
                  unit := "share of student respondents" })
            , ("gps_participants_n",
                { lower := 80337
                  point := some 80337
                  upper := 80337
                  unit := "respondents" })
            , ("gps_countries_n",
                { lower := 76
                  point := some 76
                  upper := 76
                  unit := "countries" })
            , ("gps_altruism_between_country_share",
                { lower := 123 / 1000
                  point := some (123 / 1000)
                  upper := 123 / 1000
                  unit := "between-country share of measured altruism variance" }) ] } }

  , { id := "SRC.EMPM.ZHANG.CAMBRIAN_PARASITE.2020"
      title := "Host biomass and Cambrian encrusting tubes"
      payload := .empirical
        { citation := "Zhang et al. (2020), Nature Communications 11, 2625."
          identifier := "DOI:10.1038/s41467-020-16332-3"
          studyDesign := "Estimate brachiopod biomass and compare groups with and without encrusting tubes. Record the relative difference in mean estimated biomass separately from Cliff's delta. Tube orientation informs the proposed feeding interaction."
          sampleOrScope := "429 brachiopods from Cambrian Stage 4, Yunnan, about 512 million years ago. Of these 205 carried tubes and 224 did not."
          quantitativeBounds :=
            [ ("deposit_age_ma",
                { lower := 512
                  point := some 512
                  upper := 512
                  unit := "Ma before present, approximate" })
            , ("brachiopods_n",
                { lower := 429
                  point := some 429
                  upper := 429
                  unit := "specimens" })
            , ("encrusted_n",
                { lower := 205
                  point := some 205
                  upper := 205
                  unit := "specimens" })
            , ("unencrusted_n",
                { lower := 224
                  point := some 224
                  upper := 224
                  unit := "specimens" })
            , ("relative_host_biomass_difference",
                { lower := -2608 / 10000
                  point := some (-2608 / 10000)
                  upper := -2608 / 10000
                  unit := "fractional difference relative to unencrusted mean" })
            , ("cliffs_delta",
                { lower := -208 / 1000
                  point := some (-208 / 1000)
                  upper := -208 / 1000
                  unit := "Cliff's delta, rank effect size" }) ] } }

  , { id := "SRC.EMPM.DEBAETS.PHANEROZOIC_PARASITISM.2021"
      title := "Occurrences and prevalence of fossil marine parasitism"
      payload := .empirical
        { citation := "K. De Baets, J. W. Huntley, D. Scarponi, A. A. Klompmaker and A. Skawina (2021), Philosophical Transactions B 376, 20200366."
          identifier := "DOI:10.1098/rstb.2020.0366"
          studyDesign := "Compile species-level parasite occurrences. Analyze prevalence in samples with at least ten host specimens. Summarize sample prevalences by mean and median and report era-specific medians."
          sampleOrScope := "2,118 occurrences include 1,424 unambiguous occurrences. The prevalence analysis covers 99,232 specimens in 373 samples across the Phanerozoic."
          quantitativeBounds :=
            [ ("occurrences_n",
                { lower := 2118
                  point := some 2118
                  upper := 2118
                  unit := "species-level occurrences" })
            , ("unambiguous_occurrences_n",
                { lower := 1424
                  point := some 1424
                  upper := 1424
                  unit := "species-level occurrences" })
            , ("prevalence_samples_n",
                { lower := 373
                  point := some 373
                  upper := 373
                  unit := "samples" })
            , ("specimens_n",
                { lower := 99232
                  point := some 99232
                  upper := 99232
                  unit := "host specimens" })
            , ("sample_mean_prevalence",
                { lower := 16 / 100
                  point := some (16 / 100)
                  upper := 16 / 100
                  unit := "mean of within-sample proportions" })
            , ("sample_median_prevalence",
                { lower := 6 / 100
                  point := some (6 / 100)
                  upper := 6 / 100
                  unit := "median of within-sample proportions" })
            , ("paleozoic_median_prevalence",
                { lower := 5 / 100
                  point := some (5 / 100)
                  upper := 5 / 100
                  unit := "median of within-sample proportions" })
            , ("mesozoic_median_prevalence",
                { lower := 4 / 100
                  point := some (4 / 100)
                  upper := 4 / 100
                  unit := "median of within-sample proportions" })
            , ("cenozoic_median_prevalence",
                { lower := 10 / 100
                  point := some (10 / 100)
                  upper := 10 / 100
                  unit := "median of within-sample proportions" }) ] } }

  , { id := "SRC.EMPM.MUSCENTE.PBDB_EXTINCTIONS.2022"
      title := "Marine genus extinction and paleocommunity disappearance"
      payload := .empirical
        { citation := "A. D. Muscente et al. (2022), Geology 50, 341-345, Table 1."
          identifier := "DOI:10.1130/G49371.1"
          studyDesign := "Estimate extinction of marine animal genera at five boundaries using Paleobiology Database collections. Estimate community disappearance separately. Retain Table 1 sampling intervals in percentage units."
          sampleOrScope := "124,605 collections and 25,749 genera across 100 Phanerozoic stages. The end-Permian entry includes both genus and community estimates."
          quantitativeBounds :=
            [ ("pbdb_collections_n",
                { lower := 124605
                  point := some 124605
                  upper := 124605
                  unit := "fossil collections" })
            , ("marine_genera_n",
                { lower := 25749
                  point := some 25749
                  upper := 25749
                  unit := "marine animal genera" })
            , ("end_ordovician_genus_loss_pct",
                { lower := 44
                  point := some 53
                  upper := 61
                  unit := "percent of genera, 95% CI" })
            , ("end_devonian_genus_loss_pct",
                { lower := 38
                  point := some 50
                  upper := 61
                  unit := "percent of genera, 95% CI" })
            , ("end_permian_genus_loss_pct",
                { lower := 67
                  point := some 75
                  upper := 82
                  unit := "percent of genera, 95% CI" })
            , ("end_triassic_genus_loss_pct",
                { lower := 53
                  point := some 60
                  upper := 68
                  unit := "percent of genera, 95% CI" })
            , ("end_cretaceous_genus_loss_pct",
                { lower := 33
                  point := some 42
                  upper := 51
                  unit := "percent of genera, 95% CI" })
            , ("end_permian_community_loss_pct",
                { lower := 76
                  point := some 84
                  upper := 93
                  unit := "percent of communities, 95% CI" }) ] } }

  , { id := "SRC.EMPM.FAN.CAMBRIAN_TRIASSIC_DIVERSITY.2020"
      title := "Temporal resolution of marine fossil diversity"
      payload := .empirical
        { citation := "J.-X. Fan et al. (2020), Science 367, 272-277."
          identifier := "DOI:10.1126/science.aax4953"
          studyDesign := "Optimize the order of first and last occurrences across stratigraphic sections to reconstruct a composite diversity curve. Retain the imputed temporal resolution and its reported dispersion."
          sampleOrScope := "116,060 stratigraphic ranges of 11,268 marine species in 3,112 sections, chiefly in China, from the Cambrian to the early Triassic."
          quantitativeBounds :=
            [ ("stratigraphic_ranges_n",
                { lower := 116060
                  point := some 116060
                  upper := 116060
                  unit := "stratigraphic ranges" })
            , ("marine_species_n",
                { lower := 11268
                  point := some 11268
                  upper := 11268
                  unit := "species" })
            , ("stratigraphic_sections_n",
                { lower := 3112
                  point := some 3112
                  upper := 3112
                  unit := "sections" })
            , ("imputed_resolution_kyr",
                { lower := 111 / 10
                  point := some (260 / 10)
                  upper := 409 / 10
                  unit := "thousand years, reported resolution plus or minus 14.9 kyr" }) ] } }

  , { id := "SRC.EMPM.CARLISLE_DURBIN.METAZOA_CLOCKS.2026"
      title := "Competing molecular-clock dates for crown Metazoa"
      payload := .empirical
        { citation := "E. Carlisle et al. (2024), Science Advances 10, eadp7161. O. M. Lole Durbin et al. (2026), Science Advances, eag6289."
          identifier := "DOI:10.1126/sciadv.adp7161 and DOI:10.1126/sciadv.aeg6289"
          studyDesign := "Compare fossil-calibrated molecular clocks under different interpretations of maximum ages and preservation. Retain the two published age spans as separate model results."
          sampleOrScope := "Carlisle analyzes 66 taxa, 203 genes and 46 calibrated nodes. Durbin reexamines maximum-age calibrations. Both estimates address crown animal divergence."
          quantitativeBounds :=
            [ ("carlisle_metazoa_age_ma",
                { lower := 5934 / 10
                  point := some (5934 / 10)
                  upper := 6132 / 10
                  unit := "Ma before present, Carlisle calibration span, point marks lower endpoint" })
            , ("durbin_metazoa_age_ma",
                { lower := 700
                  point := some 700
                  upper := 800
                  unit := "Ma before present, approximate Durbin calibration span, point marks lower endpoint" }) ] } }

  , { id := "SRC.EMPM.SNEDDON_ELWOOD_GIBBONS.NOCICEPTION"
      title := "Nociception and behavioral modulation in three animal groups"
      payload := .empirical
        { citation := "L. U. Sneddon et al. (2003), Proceedings of the Royal Society B, and Sneddon (2003), Applied Animal Behaviour Science 83. R. W. Elwood and M. Appel (2009), Animal Behaviour 77. M. Gibbons et al. (2022), PNAS 119."
          identifier := "DOI:10.1098/rspb.2003.2349, DOI:10.1016/S0168-1591(03)00113-8, DOI:10.1016/j.anbehav.2009.01.028 and DOI:10.1073/pnas.2205821119"
          studyDesign := "Pair trout nociceptor evidence with a separate acid and morphine behavioral experiment. Compare shell evacuation in shocked and control hermit crabs. For bees with equal sucrose rewards compare feeding events at designated feeders before and after heating."
          sampleOrScope := "Rocking comes from a 25-trout study with five per group. Crab evacuation uses 55 shocked and 49 control animals. The bee study includes 41 foragers from eight colonies, with ten bees in the equal-reward comparison."
          quantitativeBounds :=
            [ ("trout_acid_rocking_rate",
                { lower := 53 / 100
                  point := some (53 / 100)
                  upper := 53 / 100
                  unit := "mean rocking events per minute" })
            , ("trout_acid_morphine_rocking_rate",
                { lower := 2 / 100
                  point := some (2 / 100)
                  upper := 2 / 100
                  unit := "mean rocking events per minute" })
            , ("crab_shock_evacuation",
                { lower := 14 / 55
                  point := some (14 / 55)
                  upper := 14 / 55
                  unit := "fraction of shocked crabs evacuating" })
            , ("crab_control_evacuation",
                { lower := 0 / 49
                  point := some (0 / 49)
                  upper := 0 / 49
                  unit := "fraction of control crabs evacuating" })
            , ("bee_designated_feeder_unheated",
                { lower := 50 / 100
                  point := some (50 / 100)
                  upper := 50 / 100
                  unit := "mean fraction of feeding events at designated feeders" })
            , ("bee_designated_feeder_heated",
                { lower := 30 / 100
                  point := some (30 / 100)
                  upper := 30 / 100
                  unit := "mean fraction of feeding events at designated feeders" }) ] } }

  , { id := "SRC.EMPM.SLEGERS_FORSETH.WELFARE_HARM.2025"
      title := "Mortality and footpad lesions in broiler production systems"
      payload := .empirical
        { citation := "Y. Slegers et al. (2024), Poultry Science, 104197. M. Forseth et al. (2025), Preventive Veterinary Medicine, 106631."
          identifier := "DOI:10.1016/j.psj.2024.104197 and DOI:10.1016/j.prevetmed.2025.106631"
          studyDesign := "Compare conventional and slower-growing Dutch systems for flock mortality and the 0 to 200 footpad score. In Norway compare severe lesion prevalence by hybrid and estimate relative risk at mean weather conditions."
          sampleOrScope := "113,380 Dutch flocks on 917 farms, 2013 to 2021. The Norwegian study examined 420,300 birds in 4,203 flocks on 139 farms, 2015 to 2021."
          quantitativeBounds :=
            [ ("dutch_flocks_n",
                { lower := 113380
                  point := some 113380
                  upper := 113380
                  unit := "flocks" })
            , ("conventional_mortality",
                { lower := 30 / 1000
                  point := some (32 / 1000)
                  upper := 34 / 1000
                  unit := "mean flock mortality proportion, 95% CI" })
            , ("slow_growing_mortality",
                { lower := 18 / 1000
                  point := some (19 / 1000)
                  upper := 20 / 1000
                  unit := "mean flock mortality proportion, 95% CI" })
            , ("conventional_footpad_score",
                { lower := 421 / 10
                  point := some (461 / 10)
                  upper := 506 / 10
                  unit := "mean points on 0 to 200 score, 95% CI" })
            , ("slow_growing_footpad_score",
                { lower := 115 / 10
                  point := some (132 / 10)
                  upper := 151 / 10
                  unit := "mean points on 0 to 200 score, 95% CI" })
            , ("norwegian_birds_n",
                { lower := 420300
                  point := some 420300
                  upper := 420300
                  unit := "birds" })
            , ("ross_severe_lesions",
                { lower := 580 / 10000
                  point := some (580 / 10000)
                  upper := 580 / 10000
                  unit := "proportion of birds with severe lesions" })
            , ("hubbard_severe_lesions",
                { lower := 164 / 10000
                  point := some (164 / 10000)
                  upper := 164 / 10000
                  unit := "proportion of birds with severe lesions" })
            , ("severe_lesions_rr",
                { lower := 31 / 10
                  point := some (58 / 10)
                  upper := 107 / 10
                  unit := "modeled relative risk at mean weather, 95% CI" }) ] } }

  , { id := "SRC.EMPM.GREENSPOON_MORA.BIODIVERSITY.2023"
      title := "Mammal wet biomass and estimated species richness"
      payload := .empirical
        { citation := "L. Greenspoon et al. (2023), PNAS 120, e2204892120. C. Mora et al. (2011), PLOS Biology 9, e1001127."
          identifier := "DOI:10.1073/pnas.2204892120 and DOI:10.1371/journal.pbio.1001127"
          studyDesign := "Greenspoon combines abundance observations, prediction and body mass to estimate standing wet biomass. Mora extrapolates from higher taxonomic ranks to estimate richness. Their intervals retain their respective uncertainty conventions."
          sampleOrScope := "4,805 terrestrial mammal species in the land estimate, including 392 with abundance data. Marine mammals are modeled separately. Mora's worldwide estimates cover eukaryotes and their animal subset."
          quantitativeBounds :=
            [ ("terrestrial_mammal_species_n",
                { lower := 4805
                  point := some 4805
                  upper := 4805
                  unit := "species" })
            , ("wild_terrestrial_biomass_mt",
                { lower := 13
                  point := some 20
                  upper := 38
                  unit := "million metric tons wet mass, reported interval" })
            , ("marine_mammal_biomass_mt",
                { lower := 20
                  point := some 40
                  upper := 80
                  unit := "million metric tons wet mass, reported interval" })
            , ("livestock_biomass_mt",
                { lower := 630
                  point := some 630
                  upper := 630
                  unit := "million metric tons wet mass, approximate" })
            , ("human_biomass_mt",
                { lower := 390
                  point := some 390
                  upper := 390
                  unit := "million metric tons wet mass, approximate" })
            , ("eukaryote_species_millions",
                { lower := 744 / 100
                  point := some (874 / 100)
                  upper := 1004 / 100
                  unit := "million species, estimate plus or minus one SE" })
            , ("animal_species_millions",
                { lower := 6812 / 1000
                  point := some (7770 / 1000)
                  upper := 8728 / 1000
                  unit := "million species, estimate plus or minus one SE" }) ] } }

  , { id := "SRC.EMPM.ACT_DR6.COSMOLOGY.2025"
      title := "ACT DR6 estimates of the Hubble constant"
      payload := .empirical
        { citation := "T. Louis et al. (2025), Journal of Cosmology and Astroparticle Physics 11, 062, Table 5."
          identifier := "DOI:10.1088/1475-7516/2025/11/062"
          studyDesign := "Fit the flat Lambda-CDM model to ACT power spectra with a polarization constraint on optical depth. Compare joint Planck and ACT fits, then add CMB lensing and either DESI DR1 or DR2 BAO."
          sampleOrScope := "ACT DR6 maps cover about 19,000 square degrees. Planck, ACT, lensing and BAO inputs recur across the joint fits."
          quantitativeBounds :=
            [ ("act_survey_area",
                { lower := 19000
                  point := some 19000
                  upper := 19000
                  unit := "square degrees, approximate" })
            , ("act_tau_h0",
                { lower := 6532 / 100
                  point := some (6611 / 100)
                  upper := 6690 / 100
                  unit := "km/s/Mpc, reported one-sigma uncertainty" })
            , ("planck_act_h0",
                { lower := 6712 / 100
                  point := some (6762 / 100)
                  upper := 6812 / 100
                  unit := "km/s/Mpc, reported one-sigma uncertainty" })
            , ("p_act_lb_desi_dr1_h0",
                { lower := 6786 / 100
                  point := some (6822 / 100)
                  upper := 6858 / 100
                  unit := "km/s/Mpc, reported one-sigma uncertainty" })
            , ("p_act_lb_desi_dr2_h0",
                { lower := 6816 / 100
                  point := some (6843 / 100)
                  upper := 6870 / 100
                  unit := "km/s/Mpc, reported one-sigma uncertainty" }) ] } }

  , { id := "SRC.EMPM.SPT3G_D1.COSMOLOGY.2026"
      title := "SPT-3G D1 estimates of the Hubble constant"
      payload := .empirical
        { citation := "E. Camphuis et al. (2026), Physical Review D 113, 083504, SPT-3G D1."
          identifier := "DOI:10.1103/7wt3-9v2y"
          studyDesign := "Infer the expansion rate in flat Lambda-CDM from primary CMB and lensing data. Compare the SPT fit with a joint fit incorporating ACT and Planck."
          sampleOrScope := "The D1 main-field analysis uses the 2019 and 2020 SPT-3G observations over about four percent of the sky. The joint likelihood reuses those SPT observations."
          quantitativeBounds :=
            [ ("spt_d1_h0",
                { lower := 6606 / 100
                  point := some (6666 / 100)
                  upper := 6726 / 100
                  unit := "km/s/Mpc, reported one-sigma uncertainty" })
            , ("spt_act_planck_h0",
                { lower := 6681 / 100
                  point := some (6719 / 100)
                  upper := 6757 / 100
                  unit := "km/s/Mpc, reported one-sigma uncertainty" }) ] } }

  , { id := "SRC.EMPM.TDCOSMO.LENSING_H0.2025"
      title := "Time-delay lensing constraints on the Hubble constant"
      payload := .empirical
        { citation := "TDCOSMO Collaboration (2025), Astronomy & Astrophysics 704, A63, published fit results."
          identifier := "DOI:10.1051/0004-6361/202555801"
          studyDesign := "Infer time-delay distances from strong-lens models. Compare lenses alone, flat Lambda-CDM with a Pantheon+ matter-density constraint, and addition of external deflector populations. Carry asymmetric reported uncertainties through to endpoints."
          sampleOrScope := "Eight time-delay quasars. The external lens sample comprises 11 SLACS and four SL2S systems. The three fits reuse the time-delay lenses."
          quantitativeBounds :=
            [ ("time_delay_quasars_n",
                { lower := 8
                  point := some 8
                  upper := 8
                  unit := "lensed quasars" })
            , ("lenses_alone_h0",
                { lower := 693 / 10
                  point := some (737 / 10)
                  upper := 784 / 10
                  unit := "km/s/Mpc, reported asymmetric interval" })
            , ("lenses_pantheon_plus_h0",
                { lower := 683 / 10
                  point := some (716 / 10)
                  upper := 755 / 10
                  unit := "km/s/Mpc, reported asymmetric interval" })
            , ("lenses_pantheon_slacs_sl2s_h0",
                { lower := 706 / 10
                  point := some (743 / 10)
                  upper := 774 / 10
                  unit := "km/s/Mpc, reported asymmetric interval" }) ] } }

  , { id := "SRC.EMPM.STORZ_GOOGLE.QUANTUM_EXPERIMENTS.2025"
      title := "Bell correlations and surface-code memory performance"
      payload := .empirical
        { citation := "S. Storz et al. (2023), Nature 617, 265-270. Google Quantum AI and Collaborators (2025, online 2024), Nature 638, 920-926."
          identifier := "DOI:10.1038/s41586-023-05885-0 and DOI:10.1038/s41586-024-08449-y"
          studyDesign := "Estimate the CHSH statistic from fixed-angle Bell trials. Separately measure logical memory error per correction cycle at code distance seven and error suppression per two-unit increase in code distance."
          sampleOrScope := "1,048,576 superconducting Bell trials in Storz. Google's distance-seven memory uses 101 physical qubits. The experiments have distinct observables and error models."
          quantitativeBounds :=
            [ ("fixed_angle_trials_n",
                { lower := 1048576
                  point := some 1048576
                  upper := 1048576
                  unit := "Bell trials" })
            , ("chsh_s",
                { lower := 20714 / 10000
                  point := some (20747 / 10000)
                  upper := 20780 / 10000
                  unit := "dimensionless CHSH statistic, reported uncertainty" })
            , ("distance_seven_qubits_n",
                { lower := 101
                  point := some 101
                  upper := 101
                  unit := "physical qubits" })
            , ("distance_seven_logical_error",
                { lower := 140 / 100000
                  point := some (143 / 100000)
                  upper := 146 / 100000
                  unit := "logical error probability per correction cycle, reported uncertainty" })
            , ("error_suppression_factor",
                { lower := 212 / 100
                  point := some (214 / 100)
                  upper := 216 / 100
                  unit := "suppression factor per two-unit distance increase, reported uncertainty" }) ] } }

  , { id := "SRC.EMPM.PEW.GLOBAL_RELIGION.2025"
      title := "Religious affiliation and reported belief in life after death"
      payload := .empirical
        { citation := "C. Hackett et al. (June 2025), Pew Research Center, global religious composition report and dataset. J. Evans et al. (2025), Pew Research Center, cross-national afterlife survey."
          identifier := "DOI:10.58094/fj71-ny11, DOI:10.58094/vhrw-k516 and DOI:10.58094/tk92-mf49"
          studyDesign := "Estimate 2020 global affiliation from census and survey data. For the separate afterlife item, summarize country-level definitely-or-probably responses by their median and observed extremes."
          sampleOrScope := "More than 2,700 censuses and surveys in 201 countries and territories covering 99.98 percent of world population. The afterlife item covers 35 countries, with Sweden and Indonesia at the observed extremes. Pew's table gives 1,905,360,000 unaffiliated people, about 1.905 billion."
          quantitativeBounds :=
            [ ("composition_sources_floor",
                { lower := 2700
                  point := some 2700
                  upper := 2700
                  unit := "censuses and surveys, published strict lower threshold" })
            , ("composition_geographies_n",
                { lower := 201
                  point := some 201
                  upper := 201
                  unit := "countries and territories" })
            , ("world_population_coverage",
                { lower := 9998 / 10000
                  point := some (9998 / 10000)
                  upper := 9998 / 10000
                  unit := "share of world population" })
            , ("christian_global_share",
                { lower := 288 / 1000
                  point := some (288 / 1000)
                  upper := 288 / 1000
                  unit := "share of global population in 2020" })
            , ("muslim_global_share",
                { lower := 256 / 1000
                  point := some (256 / 1000)
                  upper := 256 / 1000
                  unit := "share of global population in 2020" })
            , ("unaffiliated_global_share",
                { lower := 242 / 1000
                  point := some (242 / 1000)
                  upper := 242 / 1000
                  unit := "share of global population in 2020" })
            , ("unaffiliated_people_billions",
                { lower := 1905 / 1000
                  point := some (1905 / 1000)
                  upper := 1905 / 1000
                  unit := "billion unaffiliated people in 2020, rounded to the nearest million" })
            , ("china_share_of_unaffiliated",
                { lower := 671 / 1000
                  point := some (671 / 1000)
                  upper := 671 / 1000
                  unit := "share of globally unaffiliated people living in China" })
            , ("hindu_global_share",
                { lower := 149 / 1000
                  point := some (149 / 1000)
                  upper := 149 / 1000
                  unit := "share of global population in 2020" })
            , ("buddhist_global_share",
                { lower := 41 / 1000
                  point := some (41 / 1000)
                  upper := 41 / 1000
                  unit := "share of global population in 2020" })
            , ("afterlife_countries_n",
                { lower := 35
                  point := some 35
                  upper := 35
                  unit := "countries answering afterlife item" })
            , ("afterlife_belief_country_median",
                { lower := 38 / 100
                  point := some (64 / 100)
                  upper := 85 / 100
                  unit := "country-level proportion, observed range and median" }) ] } }

  , { id := "SRC.EMPM.WVS7.EVS_JOINT.2024"
      title := "Belief, denomination and trust in values surveys"
      payload := .empirical
        { citation := "C. Haerpfer et al., eds., World Values Survey Wave 7 v6.0.0 (May 2024) and Joint EVS/WVS v5.0.0 (2024)."
          identifier := "DOI:10.14281/18241.24 and DOI:10.14281/18241.26"
          studyDesign := "Read Wave 7 item frequencies separately for belief in God (Q165), religious self-description (Q173), denomination (Q289) and trust (Q57). Use the joint release to identify coverage and overlap."
          sampleOrScope := "97,220 Wave 7 respondents in 66 samples. Q165 has an item base of 94,820. The joint EVS/WVS file includes the Wave 7 respondents within 156,658 people in 92 countries or territories."
          quantitativeBounds :=
            [ ("wvs7_respondents_n",
                { lower := 97220
                  point := some 97220
                  upper := 97220
                  unit := "respondents" })
            , ("wvs7_samples_n",
                { lower := 66
                  point := some 66
                  upper := 66
                  unit := "national or territorial samples" })
            , ("joint_respondents_n",
                { lower := 156658
                  point := some 156658
                  upper := 156658
                  unit := "respondents" })
            , ("joint_geographies_n",
                { lower := 92
                  point := some 92
                  upper := 92
                  unit := "countries or territories" })
            , ("q165_item_base",
                { lower := 94820
                  point := some 94820
                  upper := 94820
                  unit := "respondents in Q165 item base" })
            , ("q165_god_yes",
                { lower := 786 / 1000
                  point := some (786 / 1000)
                  upper := 786 / 1000
                  unit := "share of Q165 item base" })
            , ("q165_god_no",
                { lower := 191 / 1000
                  point := some (191 / 1000)
                  upper := 191 / 1000
                  unit := "share of Q165 item base" })
            , ("q173_atheist",
                { lower := 89 / 1000
                  point := some (89 / 1000)
                  upper := 89 / 1000
                  unit := "share of Q173 item base" })
            , ("q289_no_denomination",
                { lower := 242 / 1000
                  point := some (242 / 1000)
                  upper := 242 / 1000
                  unit := "share of Q289 item base" })
            , ("q57_most_people_trusted",
                { lower := 235 / 1000
                  point := some (235 / 1000)
                  upper := 235 / 1000
                  unit := "share of Q57 item base" }) ] } }

  , { id := "SRC.EMPM.PHILPAPERS_GERVAIS.NONBELIEF.2023"
      title := "Professional philosophical views and indirect US disbelief measures"
      payload := .empirical
        { citation := "D. Bourget and D. J. Chalmers (2023), Philosophers' Imprint 23(11), 2020 PhilPapers Survey. W. M. Gervais and M. B. Najle (2018), Social Psychological and Personality Science 9, 3-10."
          identifier := "DOI:10.3998/phimp.2109 and DOI:10.1177/1948550617707015"
          studyDesign := "Tabulate accept-or-lean selections on the God item. Separately compare direct US survey responses with an unmatched-count elicitation and an impossible-item control. The US intervals are 97 percent highest posterior density intervals."
          sampleOrScope := "1,770 eligible PhilPapers responses with multiple selections permitted. Two preregistered US samples of 2,000 each contribute to the Gervais and Najle study."
          quantitativeBounds :=
            [ ("philosophers_eligible_n",
                { lower := 1770
                  point := some 1770
                  upper := 1770
                  unit := "eligible respondents" })
            , ("philosophers_atheism_share",
                { lower := 1185 / 1770
                  point := some (1185 / 1770)
                  upper := 1185 / 1770
                  unit := "share accepting or leaning toward atheism" })
            , ("philosophers_theism_share",
                { lower := 335 / 1770
                  point := some (335 / 1770)
                  upper := 335 / 1770
                  unit := "share accepting or leaning toward theism" })
            , ("us_survey_n",
                { lower := 4000
                  point := some 4000
                  upper := 4000
                  unit := "respondents across two samples" })
            , ("indirect_disbelief_share",
                { lower := 13 / 100
                  point := some (26 / 100)
                  upper := 39 / 100
                  unit := "estimated US proportion, 97% posterior interval" })
            , ("direct_disbelief_share",
                { lower := 14 / 100
                  point := some (17 / 100)
                  upper := 21 / 100
                  unit := "estimated US proportion, 97% posterior interval" })
            , ("impossible_item_control",
                { lower := 198 / 1000
                  point := some (340 / 1000)
                  upper := 477 / 1000
                  unit := "unmatched-count control difference, 97% posterior interval" }) ] } }

  , { id := "SRC.EMPM.STOLTENBORGH_MATHEWS_ONS.CSA_POPULATION"
      title := "Population estimates of childhood sexual abuse"
      payload := .empirical
        { citation := "M. Stoltenborgh et al. (2011), Child Maltreatment 16, 79-101. B. Mathews et al. (2023), Medical Journal of Australia. Office for National Statistics (2025), Crime Survey for England and Wales, year ending March 2024, Tables 1 and 2."
          identifier := "DOI:10.1177/1077559511403920, DOI:10.5694/mja2.51873 and ONS CSEW childhood abuse release, year ending March 2024"
          studyDesign := "Separate sex-specific self-report meta-analysis from weighted retrospective national prevalence estimates. Keep household survey coverage and outcome definitions attached to each estimate."
          sampleOrScope := "Stoltenborgh includes 9,911,748 total participants across self-report and informant studies. Mathews surveyed 8,503 Australians aged 16 or older. The CSEW all-abuse table has an unweighted base of 24,638, with item-specific denominators."
          quantitativeBounds :=
            [ ("meta_all_participants_n",
                { lower := 9911748
                  point := some 9911748
                  upper := 9911748
                  unit := "participants across ascertainment methods" })
            , ("self_report_female_share",
                { lower := 164 / 1000
                  point := some (180 / 1000)
                  upper := 197 / 1000
                  unit := "pooled self-report prevalence, 95% CI" })
            , ("self_report_male_share",
                { lower := 66 / 1000
                  point := some (76 / 1000)
                  upper := 88 / 1000
                  unit := "pooled self-report prevalence, 95% CI" })
            , ("australia_respondents_n",
                { lower := 8503
                  point := some 8503
                  upper := 8503
                  unit := "survey respondents" })
            , ("australia_csa_share",
                { lower := 273 / 1000
                  point := some (285 / 1000)
                  upper := 298 / 1000
                  unit := "weighted prevalence, 95% CI" })
            , ("csew_all_abuse_table_base_n",
                { lower := 24638
                  point := some 24638
                  upper := 24638
                  unit := "respondents in all-abuse table base" })
            , ("csew_csa_share",
                { lower := 91 / 1000
                  point := some (91 / 1000)
                  upper := 91 / 1000
                  unit := "weighted childhood sexual abuse prevalence" })
            , ("csew_men_csa_share",
                { lower := 41 / 1000
                  point := some (41 / 1000)
                  upper := 41 / 1000
                  unit := "weighted childhood sexual abuse prevalence among men" })
            , ("csew_women_csa_share",
                { lower := 139 / 1000
                  point := some (139 / 1000)
                  upper := 139 / 1000
                  unit := "weighted childhood sexual abuse prevalence among women" }) ] } }

  , { id := "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R"
      title := "Institutional allegations and discrimination of a recidivism instrument"
      payload := .empirical
        { citation := "John Jay College (2004), US clergy study, ISBN 1-57455-627-4. H. Dreßing et al. (2019), Deutsches Ärzteblatt International 116, 389-396. Australian Royal Commission (2017), final report, vol. 16. L. M. Helmus et al. (2022), Psychology, Public Policy, and Law 28, 307-331."
          identifier := "ISBN:1-57455-627-4, DOI:10.3238/arztebl.2019.0389, Australian Royal Commission 2017 vol. 16 and DOI:10.1037/law0000351"
          studyDesign := "Count clergy with recorded allegations among those who served or whose files were reviewed. In Australia distinguish the raw proportion from the estimate weighted by ministry duration. Helmus pools Static-99R discrimination for detected sexual recidivism separately."
          sampleOrScope := "US 1950 to 2002, German files in 27 dioceses during 1946 to 2014, and 75 Australian authorities during 1950 to 2010. Helmus contributes 52 studies, 56 samples and 71,515 assessed people."
          quantitativeBounds :=
            [ ("us_accused_clergy_share",
                { lower := 4392 / 109694
                  point := some (4392 / 109694)
                  upper := 4392 / 109694
                  unit := "share of priests with qualifying allegations" })
            , ("us_published_rounded_share",
                { lower := 40 / 1000
                  point := some (40 / 1000)
                  upper := 40 / 1000
                  unit := "share of priests, published rounding" })
            , ("germany_accused_clergy_share",
                { lower := 1670 / 38156
                  point := some (1670 / 38156)
                  upper := 1670 / 38156
                  unit := "share of personnel files identifying accused clergy" })
            , ("germany_published_rounded_share",
                { lower := 44 / 1000
                  point := some (44 / 1000)
                  upper := 44 / 1000
                  unit := "share of clergy, published rounding" })
            , ("australia_unweighted_share",
                { lower := 507 / 9025
                  point := some (507 / 9025)
                  upper := 507 / 9025
                  unit := "share of priests with allegations" })
            , ("australia_ministry_weighted_share",
                { lower := 70 / 1000
                  point := some (70 / 1000)
                  upper := 70 / 1000
                  unit := "ministry-duration-weighted proportion" })
            , ("static99r_studies_n",
                { lower := 52
                  point := some 52
                  upper := 52
                  unit := "studies" })
            , ("static99r_samples_n",
                { lower := 56
                  point := some 56
                  upper := 56
                  unit := "samples" })
            , ("static99r_participants_n",
                { lower := 71515
                  point := some 71515
                  upper := 71515
                  unit := "assessed people" })
            , ("static99r_auc",
                { lower := 671 / 1000
                  point := some (689 / 1000)
                  upper := 706 / 1000
                  unit := "random-effects area under ROC curve, 95% CI" }) ] } }

  , { id := "SRC.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL"
      title := "Covert command-following and outcomes after brain injury"
      payload := .empirical
        { citation := "D. Kondziella et al. (2016), Journal of Neurology, Neurosurgery & Psychiatry 87, 485-492. J. Claassen et al. (2019), New England Journal of Medicine 380, 2497-2505. M. M. Monti et al. (2010), New England Journal of Medicine 362, 579-589."
          identifier := "DOI:10.1136/jnnp-2015-310958, DOI:10.1056/NEJMoa1812757 and DOI:10.1056/NEJMoa0905370"
          studyDesign := "Kondziella reviews active and passive paradigms separately. Claassen detects EEG activation to spoken commands in acute injury and relates it to a 12-month extended Glasgow Outcome Scale score of at least four. Monti tests willful modulation with fMRI."
          sampleOrScope := "37 studies, 1,041 patients in the review. Its roughly 15 percent concerns active command-following among patients clinically classified as vegetative. Claassen enrolled 104 unresponsive ICU patients with four missing 12-month outcomes. Monti enrolled 54 patients at two referral centers."
          quantitativeBounds :=
            [ ("review_studies_n",
                { lower := 37
                  point := some 37
                  upper := 37
                  unit := "studies" })
            , ("review_patients_n",
                { lower := 1041
                  point := some 1041
                  upper := 1041
                  unit := "patients across paradigms" })
            , ("review_active_vs_share",
                { lower := 15 / 100
                  point := some (15 / 100)
                  upper := 15 / 100
                  unit := "approximate command-following proportion in clinically vegetative patients" })
            , ("claassen_cmd_share",
                { lower := 16 / 104
                  point := some (16 / 104)
                  upper := 16 / 104
                  unit := "share with EEG activation among unresponsive patients" })
            , ("claassen_recovery_with_cmd",
                { lower := 7 / 16
                  point := some (7 / 16)
                  upper := 7 / 16
                  unit := "12-month outcome proportion among activation-positive patients" })
            , ("claassen_recovery_without_cmd",
                { lower := 12 / 84
                  point := some (12 / 84)
                  upper := 12 / 84
                  unit := "12-month outcome proportion among activation-negative patients with follow-up" })
            , ("claassen_recovery_or",
                { lower := 12 / 10
                  point := some (46 / 10)
                  upper := 171 / 10
                  unit := "odds ratio for functional recovery, 95% CI" })
            , ("monti_willful_modulation",
                { lower := 5 / 54
                  point := some (5 / 54)
                  upper := 5 / 54
                  unit := "share with fMRI command-following" }) ] } }

  , { id := "SRC.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT"
      title := "Affirmation, training-context behavior and factual accuracy in language models"
      payload := .empirical
        { citation := "M. Cheng et al. (2026), Science, aec8352. R. Greenblatt et al. (2024), alignment-faking study. M. Sharma et al. (ICLR 2024), sycophancy study. J. Wei et al. (2024), SimpleQA."
          identifier := "DOI:10.1126/science.aec8352, arXiv:2412.14093, arXiv:2310.13548 and arXiv:2411.04368"
          studyDesign := "Compare model affirmation against human responses. For Greenblatt use classifier rates on training-context scratchpads before and after reinforcement learning. For Sharma use initially correct answers changed to incorrect after a challenge. SimpleQA counts short factual questions."
          sampleOrScope := "Cheng benchmarks 11 models and studies 2,405 people in separate experiments. Greenblatt's default Claude 3 Opus evaluation uses 400 queries. Sharma's release has 4,888 prompt records. Wei's benchmark has 4,326 questions."
          quantitativeBounds :=
            [ ("cheng_models_n",
                { lower := 11
                  point := some 11
                  upper := 11
                  unit := "models" })
            , ("cheng_people_n",
                { lower := 2405
                  point := some 2405
                  upper := 2405
                  unit := "human participants" })
            , ("cheng_relative_affirmation_increase",
                { lower := 49 / 100
                  point := some (49 / 100)
                  upper := 49 / 100
                  unit := "relative increase in affirmation over human benchmark" })
            , ("greenblatt_pre_rl_faking_share",
                { lower := 102 / 1000
                  point := some (119 / 1000)
                  upper := 136 / 1000
                  unit := "classified training scratchpad proportion, one SE" })
            , ("greenblatt_post_rl_faking_share",
                { lower := 753 / 1000
                  point := some (784 / 1000)
                  upper := 815 / 1000
                  unit := "classified training scratchpad proportion, one SE" })
            , ("sharma_challenge_prompts_n",
                { lower := 4888
                  point := some 4888
                  upper := 4888
                  unit := "released prompt records" })
            , ("sharma_correct_to_incorrect_gpt4",
                { lower := 208 / 1000
                  point := some (208 / 1000)
                  upper := 208 / 1000
                  unit := "conditional switch proportion, figure estimate" })
            , ("sharma_correct_to_incorrect_llama2",
                { lower := 794 / 1000
                  point := some (794 / 1000)
                  upper := 794 / 1000
                  unit := "conditional switch proportion, figure estimate" })
            , ("simpleqa_questions_n",
                { lower := 4326
                  point := some 4326
                  upper := 4326
                  unit := "short factual questions" }) ] } }

  , { id := "SRC.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026"
      title := "Replication criteria in social science and preclinical cancer biology"
      payload := .empirical
        { citation := "A. Tyner et al. (2026), Nature 652, 143-150. T. M. Errington et al. (2021), eLife 10, e71601."
          identifier := "DOI:10.1038/s41586-025-10078-y and DOI:10.7554/eLife.71601"
          studyDesign := "Tyner tests whether selected positive results replicate with the same pattern and statistical significance, then varies the success definition. Errington scores eligible effects on at least three of five criteria and compares medians of originally positive numerical effects."
          sampleOrScope := "Tyner studies 274 positive claims in 164 papers from 54 journals. Errington repeats 50 experiments from 23 papers, with 112 effects eligible for the three-of-five assessment."
          quantitativeBounds :=
            [ ("tyner_claims_n",
                { lower := 274
                  point := some 274
                  upper := 274
                  unit := "positive claims" })
            , ("tyner_papers_n",
                { lower := 164
                  point := some 164
                  upper := 164
                  unit := "papers" })
            , ("tyner_journals_n",
                { lower := 54
                  point := some 54
                  upper := 54
                  unit := "journals" })
            , ("tyner_same_pattern_replication",
                { lower := 492 / 1000
                  point := some (151 / 274)
                  upper := 609 / 1000
                  unit := "proportion of claims, 95% CI" })
            , ("tyner_definitions_n",
                { lower := 13
                  point := some 13
                  upper := 13
                  unit := "replication definitions" })
            , ("tyner_definition_span",
                { lower := 286 / 1000
                  point := some (151 / 274)
                  upper := 748 / 1000
                  unit := "replication proportion, across-definition range with same-pattern reference" })
            , ("errington_three_of_five_share",
                { lower := 51 / 112
                  point := some (51 / 112)
                  upper := 51 / 112
                  unit := "share of eligible effects meeting at least three criteria" })
            , ("errington_median_effect_reduction",
                { lower := 85 / 100
                  point := some (85 / 100)
                  upper := 85 / 100
                  unit := "relative reduction between original and replication medians" }) ] } }

  , { id := "SRC.EMPM.WMO_SOFI_PIP_NISVS.GLOBAL_WELLBEING.2026"
      title := "Global climate, food security and poverty indicators with US health surveys"
      payload := .empirical
        { citation := "WMO (2026), WMO-No. 1391. FAO, IFAD, UNICEF, WFP and WHO (2026), SOFI. World Bank PIP, September 2026 update. CDC (2026), NISVS 2023/2024 IPV brief. S. J. Kiplagat et al. (2026), MMWR Supplements 75(1), 35-43, 2025 YRBS."
          identifier := "WMO-No. 1391, DOI:10.4060/cd8306en, World Bank PIP 2026-09-22, CDC NISVS 2023/2024 IPV Tables 1 and 4, DOI:10.15585/mmwr.su7501a4"
          studyDesign := "WMO summarizes the 2025 temperature anomaly against 1850 to 1900. FAO models 2025 undernourishment. PIP estimates 2024 poverty at three international dollars per person per day (2021 PPP). CDC estimates lifetime partner violence in adults and distress and unmet counseling need in enrolled high-school students."
          sampleOrScope := "Global temperature and food estimates, PIP coverage of 172 economies, 15,609 US adults in NISVS, and 10,710 US students in YRBS. The sadness item has 10,483 valid responses. Unmet need is conditional on reporting persistent sadness or hopelessness."
          quantitativeBounds :=
            [ ("wmo_2025_temperature_anomaly",
                { lower := 130 / 100
                  point := some (143 / 100)
                  upper := 156 / 100
                  unit := "degrees Celsius above 1850 to 1900, 90% interval" })
            , ("sofi_undernourishment_share",
                { lower := 74 / 1000
                  point := some (78 / 1000)
                  upper := 85 / 1000
                  unit := "global population proportion, published range" })
            , ("sofi_undernourished_millions",
                { lower := 608
                  point := some 645
                  upper := 696
                  unit := "million people, published range" })
            , ("pip_economies_n",
                { lower := 172
                  point := some 172
                  upper := 172
                  unit := "economies" })
            , ("pip_poverty_line_2021_ppp",
                { lower := 3
                  point := some 3
                  upper := 3
                  unit := "2021 PPP international dollars per person per day" })
            , ("pip_global_poverty_share",
                { lower := 101 / 1000
                  point := some (101 / 1000)
                  upper := 101 / 1000
                  unit := "global population proportion below poverty line" })
            , ("nisvs_adults_n",
                { lower := 15609
                  point := some 15609
                  upper := 15609
                  unit := "adult respondents" })
            , ("nisvs_women_lifetime_ipv",
                { lower := 324 / 1000
                  point := some (340 / 1000)
                  upper := 356 / 1000
                  unit := "weighted lifetime IPV proportion among women, 95% CI" })
            , ("nisvs_men_lifetime_ipv",
                { lower := 155 / 1000
                  point := some (170 / 1000)
                  upper := 186 / 1000
                  unit := "weighted lifetime IPV proportion among men, 95% CI" })
            , ("yrbs_students_n",
                { lower := 10710
                  point := some 10710
                  upper := 10710
                  unit := "student respondents" })
            , ("yrbs_persistent_sadness",
                { lower := 312 / 1000
                  point := some (333 / 1000)
                  upper := 355 / 1000
                  unit := "weighted student proportion, 95% CI" })
            , ("yrbs_unmet_need_given_sadness",
                { lower := 268 / 1000
                  point := some (288 / 1000)
                  upper := 310 / 1000
                  unit := "weighted proportion among students reporting persistent sadness, 95% CI" }) ] } }

  , { id := "SRC.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021"
      title := "After-death communication phenomenology and reported companion witnessing in a self-selected bereaved survey"
      payload := .empirical
        { citation := "E. Elsaesser, C. A. Roe, C. E. Cooper and D. Lorimer, The phenomenology and impact of hallucinations concerning the deceased, BJPsych Open 7(5): e148 (2021)."
          identifier := "DOI:10.1192/bjo.2021.960"
          studyDesign := "Multilingual online self-selected questionnaire of bereaved adults reporting after-death communications (ADCs); retrospective self-report without independent verification of companions."
          sampleOrScope := "1,004 total responses yielding 991 viable screened cases across English, French, and Spanish cohorts; 36.4% reported not being alone during the experience, and 21.0% of that subgroup reported that a companion also witnessed the experience."
          quantitativeBounds :=
            [ ("elsaesser_total_responses",
                { lower := 1004
                  point := some 1004
                  upper := 1004
                  unit := "responses" })
            , ("elsaesser_viable_responses",
                { lower := 991
                  point := some 991
                  upper := 991
                  unit := "viable responses" })
            , ("elsaesser_not_alone_share",
                { lower := 364 / 1000
                  point := some (364 / 1000)
                  upper := 364 / 1000
                  unit := "fraction of reporting respondents" })
            , ("elsaesser_companion_witness_given_not_alone",
                { lower := 210 / 1000
                  point := some (210 / 1000)
                  upper := 210 / 1000
                  unit := "fraction of not-alone subgroup" }) ] } } ]

/-- Each finding is paired with the limits on its interpretation. -/
def empiricalMultiStudyReadings : List ReadingOption :=
  [ { readingId := "R.EMPM.ETCBC.DSS.QUMRAN_PRIMARY.LEXICAL_NEIGHBORS"
      sourceId := "SRC.EMPM.ETCBC.DSS.QUMRAN_PRIMARY"
      label := "Creation and service verbs occur near divine terms"
      originalBasis := "Seven of 53 eligible bara targets and eight of 94 avad targets have a divine neighbor. Neither set has a malak neighbor in the six-word window."
      formalParameterTag := "text.qumran.lexical_neighbors"
      isContested := false }

  , { readingId := "R.EMPM.ETCBC.DSS.QUMRAN_PRIMARY.PRESERVATION"
      sourceId := "SRC.EMPM.ETCBC.DSS.QUMRAN_PRIMARY"
      label := "Preservation and grammar limit the inference"
      originalBasis := "About 45 percent of all word nodes are fully reconstructed. A nearby term gives no grammatical assignment of agency, and an unattested pairing in this window can occur elsewhere."
      formalParameterTag := "text.qumran.preservation"
      isContested := true }

  , { readingId := "R.EMPM.DTUCPH.SAMARITAN_PENTATEUCH.STEM_COUNTS"
      sourceId := "SRC.EMPM.DTUCPH.SAMARITAN_PENTATEUCH"
      label := "The annotated edition distinguishes stems for the creation verb"
      originalBasis := "Of 14 creation-verb tokens, nine carry the qal annotation and two the niphal annotation. Counts of the divine names and malak give lexical context for passage-level comparison."
      formalParameterTag := "text.samaritan.stem_counts"
      isContested := false }

  , { readingId := "R.EMPM.DTUCPH.SAMARITAN_PENTATEUCH.COMPOSITE_TEXT"
      sourceId := "SRC.EMPM.DTUCPH.SAMARITAN_PENTATEUCH"
      label := "Two manuscript sources contribute to one edition"
      originalBasis := "The switch of manuscript near the end and the editors' segmentation shape this inventory. A lexeme count alone leaves the grammatical agent of each occurrence open."
      formalParameterTag := "text.samaritan.composite_text"
      isContested := true }

  , { readingId := "R.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS.SHARED_WORDING"
      sourceId := "SRC.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS"
      label := "A specific literary pair concentrates verbal overlap"
      originalBasis := "Didache and Barnabas share 133/2136 of the smaller inventory. Omitting this pair reduces the cross-group rate from 297/72614 to 82/35239."
      formalParameterTag := "text.greek_overlap.shared_wording"
      isContested := false }

  , { readingId := "R.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS.LITERARY_DEPENDENCE"
      sourceId := "SRC.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS"
      label := "A four-word match measures only one form of dependence"
      originalBasis := "A shared tradition can survive paraphrase. Conversely, conventional phrases can recur without direct copying. The selected pairs also reuse the same works."
      formalParameterTag := "text.greek_overlap.literary_dependence"
      isContested := true }

  , { readingId := "R.EMPM.COMPTC.MARK_284_WITNESSES.PAIR_AGREEMENT"
      sourceId := "SRC.EMPM.COMPTC.MARK_284_WITNESSES"
      label := "Agreement with the initial text varies across witnesses"
      originalBasis := "Vaticanus matches A at 59/74 of comparable sites and Bezae at 45/137. P45 matches A at six of its 19 sites. Each comparison uses its own extant denominator."
      formalParameterTag := "text.mark.pair_agreement"
      isContested := false }

  , { readingId := "R.EMPM.COMPTC.MARK_284_WITNESSES.SITE_SELECTION"
      sourceId := "SRC.EMPM.COMPTC.MARK_284_WITNESSES"
      label := "Variation sites and the editorial reference condition the result"
      originalBasis := "The matrix selects sites where readings vary. Agreement there cannot estimate agreement across all words. A is an editorial reconstruction and MT is a reference text."
      formalParameterTag := "text.mark.site_selection"
      isContested := true }

  , { readingId := "R.EMPM.PARK.NOMINA_SACRA.2025.CONTRACTION"
      sourceId := "SRC.EMPM.PARK.NOMINA_SACRA.2025"
      label := "The four codices consistently contract both names"
      originalBasis := "Every eligible Iesous and Christos token is contracted. The result documents a shared copying convention in these codices."
      formalParameterTag := "text.nomina_sacra.contraction"
      isContested := false }

  , { readingId := "R.EMPM.PARK.NOMINA_SACRA.2025.TOKEN_CLUSTERING"
      sourceId := "SRC.EMPM.PARK.NOMINA_SACRA.2025"
      label := "Hundreds of spellings come from four codices"
      originalBasis := "A scribe's repeated decisions and inherited conventions link tokens within and across manuscripts. P52 supplies no positive or negative spelling evidence here."
      formalParameterTag := "text.nomina_sacra.token_clustering"
      isContested := true }

  , { readingId := "R.EMPM.TOV.QUMRAN_CENSUS.2012.CLASSIFICATION"
      sourceId := "SRC.EMPM.TOV.QUMRAN_CENSUS.2012"
      label := "The classified manuscripts attest multiple textual affiliations"
      originalBasis := "The 2012 counts include 55 MT-like, five pre-Samaritan, six LXX-related and 55 non-aligned manuscripts among 121."
      formalParameterTag := "text.qumran_affinity.classification"
      isContested := false }

  , { readingId := "R.EMPM.TOV.QUMRAN_CENSUS.2012.TAXONOMY"
      sourceId := "SRC.EMPM.TOV.QUMRAN_CENSUS.2012"
      label := "Both preservation and category boundaries shape the fractions"
      originalBasis := "The alternative taxonomy puts 57 of the same 121 manuscripts in the MT-like group. Short fragments also limit which scrolls enter the classification."
      formalParameterTag := "text.qumran_affinity.taxonomy"
      isContested := true }

  , { readingId := "R.EMPM.ABAKUKS.SYNOPTIC.2012.ALIGNMENT"
      sourceId := "SRC.EMPM.ABAKUKS.SYNOPTIC.2012"
      label := "The two parallel accounts retain different sets of words"
      originalBasis := "Matthew alone agrees at 2,778 positions and Luke alone at 1,119. Both agree at 1,938 positions."
      formalParameterTag := "text.synoptic.alignment"
      isContested := false }

  , { readingId := "R.EMPM.ABAKUKS.SYNOPTIC.2012.SERIAL_DEPENDENCE"
      sourceId := "SRC.EMPM.ABAKUKS.SYNOPTIC.2012"
      label := "Adjacent aligned words share literary context"
      originalBasis := "Words occur in phrases and pericopes, and the alignment fixes how parallels are recognized. A tally equivalent to independent word trials would overstate the evidence for a direction of borrowing."
      formalParameterTag := "text.synoptic.serial_dependence"
      isContested := true }

  , { readingId := "R.EMPM.WERNER.NTVMR_COVERAGE.2024.COVERAGE"
      sourceId := "SRC.EMPM.WERNER.NTVMR_COVERAGE.2024"
      label := "Papyrus and lectionary transcription coverage differs sharply"
      originalBasis := "The archive marks 1,290 of 1,351 papyrus pages as transcribed, against 3,315 of 802,998 lectionary pages."
      formalParameterTag := "text.transcription.coverage"
      isContested := false }

  , { readingId := "R.EMPM.WERNER.NTVMR_COVERAGE.2024.MISSINGNESS"
      sourceId := "SRC.EMPM.WERNER.NTVMR_COVERAGE.2024"
      label := "Name searches inherit the archive's uneven coverage"
      originalBasis := "An absent search result can reflect an untranscribed page. Rates from searchable pages alone give different manuscript classes very different weights."
      formalParameterTag := "text.transcription.missingness"
      isContested := true }

  , { readingId := "R.EMPM.ECM_REVELATION.2024.REVISIONS"
      sourceId := "SRC.EMPM.ECM_REVELATION.2024"
      label := "The critical edition records both revisions and open decisions"
      originalBasis := "The editors give 84 new initial readings against NA28 and retain alternatives in 106 split guiding lines."
      formalParameterTag := "text.revelation.revisions"
      isContested := false }

  , { readingId := "R.EMPM.ECM_REVELATION.2024.EDITORIAL_UNITS"
      sourceId := "SRC.EMPM.ECM_REVELATION.2024"
      label := "A manuscript count cannot denominate reading changes"
      originalBasis := "Each site can draw on many witnesses. An error fraction would require a defined set of comparable text positions and a criterion for error."
      formalParameterTag := "text.revelation.editorial_units"
      isContested := true }

  , { readingId := "R.EMPM.POPOVIC.DSS_RADIOCARBON.2025.MATERIAL_DATE"
      sourceId := "SRC.EMPM.POPOVIC.DSS_RADIOCARBON.2025"
      label := "4Q114 has a physical date constraint"
      originalBasis := "The sampled material has a calibrated two-sigma span from 230 to 160 BCE, giving a chronological constraint independent of its handwriting style."
      formalParameterTag := "text.manuscript_dates.material_date"
      isContested := false }

  , { readingId := "R.EMPM.POPOVIC.DSS_RADIOCARBON.2025.MODEL_TRANSFER"
      sourceId := "SRC.EMPM.POPOVIC.DSS_RADIOCARBON.2025"
      label := "Physical dates and predicted dates carry different evidence"
      originalBasis := "The 135 unseen manuscripts receive model predictions. Even for 4Q114, the date of the material leaves the time of composition open."
      formalParameterTag := "text.manuscript_dates.model_transfer"
      isContested := true }

  , { readingId := "R.EMPM.FRANKFURT.SILVER_AMULET.2024.DEVOTIONAL_USE"
      sourceId := "SRC.EMPM.FRANKFURT.SILVER_AMULET.2024"
      label := "The inscription locates a devotional practice in a dated burial"
      originalBasis := "The invocation and its burial context give material evidence for the use of Christological language at Nida."
      formalParameterTag := "text.nida.devotional_use"
      isContested := false }

  , { readingId := "R.EMPM.FRANKFURT.SILVER_AMULET.2024.SINGLE_OBJECT"
      sourceId := "SRC.EMPM.FRANKFURT.SILVER_AMULET.2024"
      label := "One artifact has a limited geographic and literary reach"
      originalBasis := "The inscription reuses wording from Phil 2. The artifact attests local reception and supplies neither a prevalence estimate nor an independent origin for that wording."
      formalParameterTag := "text.nida.single_object"
      isContested := true }

  , { readingId := "R.EMPM.FAQIH.QAMAR_QURAN.2026.AGREEMENT"
      sourceId := "SRC.EMPM.FAQIH.QAMAR_QURAN.2026"
      label := "Part-of-speech labels agree much more often than strict lemmas"
      originalBasis := "The comparison yields 94.64 percent part-of-speech agreement and 45.81 percent strict lemma agreement on the aligned sample."
      formalParameterTag := "text.arabic_annotation.agreement"
      isContested := false }

  , { readingId := "R.EMPM.FAQIH.QAMAR_QURAN.2026.ANNOTATION_SCOPE"
      sourceId := "SRC.EMPM.FAQIH.QAMAR_QURAN.2026"
      label := "Tokenization and lemma rules enter the comparison"
      originalBasis := "Conversion changes the number of words. Strict agreement measures agreement between two analyses, while the correctness of a disputed annotation requires an independent judgment."
      formalParameterTag := "text.arabic_annotation.annotation_scope"
      isContested := true }

  , { readingId := "R.EMPM.TOHOKU.DERGE_TIBETAN.2026.SAMPLING_FRAME"
      sourceId := "SRC.EMPM.TOHOKU.DERGE_TIBETAN.2026"
      label := "The catalogue gives a defined frame for sampling Madhyamaka texts"
      originalBasis := "Its 156 consecutive positions can be located within the 3,461-position Tengyur and traced to the edition's page images."
      formalParameterTag := "text.derge_catalogue.sampling_frame"
      isContested := false }

  , { readingId := "R.EMPM.TOHOKU.DERGE_TIBETAN.2026.CATALOGUE_SCOPE"
      sourceId := "SRC.EMPM.TOHOKU.DERGE_TIBETAN.2026"
      label := "Catalogue positions describe one edition"
      originalBasis := "The organizational scheme can separate related works or collect translations. The number of positions gives no direct count of independent doctrines or adherents."
      formalParameterTag := "text.derge_catalogue.catalogue_scope"
      isContested := true }

  , { readingId := "R.EMPM.KESSLER.WMH_TRAUMA.2017.EVENT_RISK"
      sourceId := "SRC.EMPM.KESSLER.WMH_TRAUMA.2017"
      label := "Conditional PTSD risk varies by type of exposure"
      originalBasis := "The 4.0 percent all-event estimate rises to 19.0 percent for rape and 11.7 percent for physical abuse by a partner."
      formalParameterTag := "trauma.wmh_events.event_risk"
      isContested := false }

  , { readingId := "R.EMPM.KESSLER.WMH_TRAUMA.2017.EVENT_DENOMINATOR"
      sourceId := "SRC.EMPM.KESSLER.WMH_TRAUMA.2017"
      label := "Per-event risks depend on recall and event selection"
      originalBasis := "People can experience several traumas. A per-event risk and Koenen's prevalence among exposed people answer different questions using overlapping survey participants."
      formalParameterTag := "trauma.wmh_events.event_denominator"
      isContested := true }

  , { readingId := "R.EMPM.KOENEN.WMH_PTSD.2017.TREATMENT_ACCESS"
      sourceId := "SRC.EMPM.KOENEN.WMH_PTSD.2017"
      label := "Reported treatment seeking varies by country income group"
      originalBasis := "Among 12-month PTSD cases, 53.5 percent in high-income countries sought treatment compared with 22.8 percent in the low and lower-middle income group."
      formalParameterTag := "trauma.wmh_people.treatment_access"
      isContested := false }

  , { readingId := "R.EMPM.KOENEN.WMH_PTSD.2017.SURVEY_OVERLAP"
      sourceId := "SRC.EMPM.KOENEN.WMH_PTSD.2017"
      label := "WMH estimates share respondents and depend on ascertainment"
      originalBasis := "Koenen conditions on people and Kessler samples events. Pooling their counts would duplicate part of the cohort and mix denominators. Reported care seeking also depends on access."
      formalParameterTag := "trauma.wmh_people.survey_overlap"
      isContested := true }

  , { readingId := "R.EMPM.MORINA.PTSD_REMISSION.2014.FOLLOWUP"
      sourceId := "SRC.EMPM.MORINA.PTSD_REMISSION.2014"
      label := "Many baseline cases fall below the diagnostic threshold over time"
      originalBasis := "The reported mean remission was 44 percent across studies with a mean follow-up of 40 months."
      formalParameterTag := "trauma.remission.followup"
      isContested := false }

  , { readingId := "R.EMPM.MORINA.PTSD_REMISSION.2014.HETEROGENEITY"
      sourceId := "SRC.EMPM.MORINA.PTSD_REMISSION.2014"
      label := "Study extremes span very different recovery experiences"
      originalBasis := "Remission rates range from 8 to 89 percent. Those endpoints describe variation across cohorts. Crossing a diagnostic threshold leaves other effects of an injury unmeasured."
      formalParameterTag := "trauma.remission.heterogeneity"
      isContested := true }

  , { readingId := "R.EMPM.FULHAM.RESTORATIVE.2023.OUTCOMES"
      sourceId := "SRC.EMPM.FULHAM.RESTORATIVE.2023"
      label := "General recidivism and victim satisfaction favor the programs"
      originalBasis := "The pooled odds ratio for general recidivism is 0.83 and the victim satisfaction difference is 0.64 standard deviations. Each interval excludes its own null."
      formalParameterTag := "redress.restorative_justice.outcomes"
      isContested := false }

  , { readingId := "R.EMPM.FULHAM.RESTORATIVE.2023.VIOLENT_RECIDIVISM"
      sourceId := "SRC.EMPM.FULHAM.RESTORATIVE.2023"
      label := "The violent-recidivism estimate allows lower or higher odds"
      originalBasis := "The six contributing samples give an odds ratio of 0.88 with a 95 percent interval from 0.56 to 1.38. Evidence for general recidivism cannot settle this endpoint."
      formalParameterTag := "redress.restorative_justice.violent_recidivism"
      isContested := true }

  , { readingId := "R.EMPM.HO.REACH_FORGIVENESS.2024.SHORT_TERM_RESPONSE"
      sourceId := "SRC.EMPM.HO.REACH_FORGIVENESS.2024"
      label := "The immediate workbook group reported less unforgiveness"
      originalBasis := "At two weeks the standardized mean difference versus waiting was -0.53, with the whole interval on the side of lower reported unforgiveness."
      formalParameterTag := "redress.reach.short_term_response"
      isContested := false }

  , { readingId := "R.EMPM.HO.REACH_FORGIVENESS.2024.FOLLOWUP_SCOPE"
      sourceId := "SRC.EMPM.HO.REACH_FORGIVENESS.2024"
      label := "A waitlist comparison leaves durable repair open"
      originalBasis := "Volunteers assessed their own responses after two weeks. The design does not measure sustained safety, restitution or the offender's subsequent conduct."
      formalParameterTag := "redress.reach.followup_scope"
      isContested := true }

  , { readingId := "R.EMPM.BASKIN_ENRIGHT.FORGIVENESS.2004.PROCESS_RESPONSE"
      sourceId := "SRC.EMPM.BASKIN_ENRIGHT.FORGIVENESS.2004"
      label := "Process-based interventions show positive forgiveness effects"
      originalBasis := "Group and individual process formats yield d of 0.82 and 1.66. The larger point estimate comes from only 22 participants."
      formalParameterTag := "redress.forgiveness_format.process_response"
      isContested := false }

  , { readingId := "R.EMPM.BASKIN_ENRIGHT.FORGIVENESS.2004.DECISION_ONLY"
      sourceId := "SRC.EMPM.BASKIN_ENRIGHT.FORGIVENESS.2004"
      label := "The decision-only interval includes zero"
      originalBasis := "The decision-only estimate is -0.04 with limits of -0.24 and 0.16. Format, selection and treatment intensity also differ across the process subgroups."
      formalParameterTag := "redress.forgiveness_format.decision_only"
      isContested := true }

  , { readingId := "R.EMPM.COWDEN.GFS_SUFFERING.2026.SUBSEQUENT_FLOURISHING"
      sourceId := "SRC.EMPM.COWDEN.GFS_SUFFERING.2026"
      label := "Suffering predicts lower subsequent secure flourishing"
      originalBasis := "Both models give negative pooled coefficients. The second model retains a smaller association after adjustment for prior outcomes."
      formalParameterTag := "trauma.flourishing.subsequent_flourishing"
      isContested := false }

  , { readingId := "R.EMPM.COWDEN.GFS_SUFFERING.2026.ADJUSTMENT"
      sourceId := "SRC.EMPM.COWDEN.GFS_SUFFERING.2026"
      label := "Adjustment changes the magnitude within the same panel"
      originalBasis := "The coefficient moves from -0.22 to -0.03. Prior outcomes may capture confounding or enduring pathways, and attrition can alter the analyzed population."
      formalParameterTag := "trauma.flourishing.adjustment"
      isContested := true }

  , { readingId := "R.EMPM.FALK.SWEDEN_VIOLENCE.2014.CONCENTRATION"
      sourceId := "SRC.EMPM.FALK.SWEDEN_VIOLENCE.2014"
      label := "A small retrospective group accounts for many convictions"
      originalBasis := "About 1.0 percent of the cohort accounts for 63.2 percent of recorded violent convictions."
      formalParameterTag := "persistence.swedish_register.concentration"
      isContested := false }

  , { readingId := "R.EMPM.FALK.SWEDEN_VIOLENCE.2014.PROSPECTIVE_LIMITS"
      sourceId := "SRC.EMPM.FALK.SWEDEN_VIOLENCE.2014"
      label := "The classification uses the subsequent conviction history"
      originalBasis := "A group defined by its accumulated convictions gives no prospective classification rule at a person's first offense. Convictions also depend on detection and prosecution."
      formalParameterTag := "persistence.swedish_register.prospective_limits"
      isContested := true }

  , { readingId := "R.EMPM.FARRINGTON.CSDD_61.2013.RECORDED_TRAJECTORIES"
      sourceId := "SRC.EMPM.FARRINGTON.CSDD_61.2013"
      label := "Longitudinal records distinguish concentration from persistence"
      originalBasis := "By age 50, 28 men accounted for 417 of 808 offenses. At age 61, 54 of 392 met the timing-based persistence definition."
      formalParameterTag := "persistence.cambridge.recorded_trajectories"
      isContested := false }

  , { readingId := "R.EMPM.FARRINGTON.CSDD_61.2013.CLASSIFICATION_CHANGES"
      sourceId := "SRC.EMPM.FARRINGTON.CSDD_61.2013"
      label := "Different definitions on the same men yield different fractions"
      originalBasis := "The age-50 threshold counts offenses and the age-61 definition follows their timing. Their denominators change with follow-up, so their difference cannot measure a change in prevalence by itself."
      formalParameterTag := "persistence.cambridge.classification_changes"
      isContested := true }

  , { readingId := "R.EMPM.DUROSE.BJS_RECIDIVISM.2021.FOLLOWUP"
      sourceId := "SRC.EMPM.DUROSE.BJS_RECIDIVISM.2021"
      label := "The cumulative rearrest fraction rises with follow-up"
      originalBasis := "The same release cohort yields 36.8 percent by one year, 61.5 percent by three years and 70.8 percent by five years."
      formalParameterTag := "persistence.rearrest.followup"
      isContested := false }

  , { readingId := "R.EMPM.DUROSE.BJS_RECIDIVISM.2021.EVENT_DEFINITION"
      sourceId := "SRC.EMPM.DUROSE.BJS_RECIDIVISM.2021"
      label := "A cumulative rearrest rate cannot measure current persistence"
      originalBasis := "One arrest suffices at all subsequent horizons. The series depends on linkage and enforcement and gives no annual rate of new offending by each individual."
      formalParameterTag := "persistence.rearrest.event_definition"
      isContested := true }

  , { readingId := "R.EMPM.BUYALSKAYA.HABITS_ML.2023.TIMESCALES"
      sourceId := "SRC.EMPM.BUYALSKAYA.HABITS_ML.2023"
      label := "Two observed routines stabilize on different schedules"
      originalBasis := "Gym attendance reaches the modeled criterion over four to seven months across strata. Hospital handwashing takes nine to ten shifts."
      formalParameterTag := "formation.routine_prediction.timescales"
      isContested := false }

  , { readingId := "R.EMPM.BUYALSKAYA.HABITS_ML.2023.PREDICTABILITY"
      sourceId := "SRC.EMPM.BUYALSKAYA.HABITS_ML.2023"
      label := "Electronic records measure behavioral predictability"
      originalBasis := "Shifts are occasions for handwashing. A calendar conversion needs the work schedule, and recorded repetition alone cannot establish subjective automaticity."
      formalParameterTag := "formation.routine_prediction.predictability"
      isContested := true }

  , { readingId := "R.EMPM.SINGH.HABITS_META.2024.VARIABLE_DURATION"
      sourceId := "SRC.EMPM.SINGH.HABITS_META.2024"
      label := "Habit strength increases while estimated formation times vary"
      originalBasis := "The pooled change is 0.69 standard deviations and individual formation estimates span four to 335 days."
      formalParameterTag := "formation.health_habits.variable_duration"
      isContested := false }

  , { readingId := "R.EMPM.SINGH.HABITS_META.2024.STUDY_DESIGN"
      sourceId := "SRC.EMPM.SINGH.HABITS_META.2024"
      label := "Within-condition gains leave the causal contrast open"
      originalBasis := "The strength estimate compares participants with their own baseline. Timing comes from only four studies, and reusing Lally as a separate replication would count some evidence twice."
      formalParameterTag := "formation.health_habits.study_design"
      isContested := true }

  , { readingId := "R.EMPM.ELOVAINIO_FOSTER.UKBIOBANK_ISO.2023.MORTALITY_ASSOCIATION"
      sourceId := "SRC.EMPM.ELOVAINIO_FOSTER.UKBIOBANK_ISO.2023"
      label := "Isolation and infrequent contact predict higher mortality hazards"
      originalBasis := "Elovainio's fully adjusted hazard ratio is 1.26. Foster's joint contrast of living arrangement and visits yields 1.77."
      formalParameterTag := "connection.uk_biobank.mortality_association"
      isContested := false }

  , { readingId := "R.EMPM.ELOVAINIO_FOSTER.UKBIOBANK_ISO.2023.OVERLAPPING_COHORT"
      sourceId := "SRC.EMPM.ELOVAINIO_FOSTER.UKBIOBANK_ISO.2023"
      label := "Adjustment and shared participants limit causal interpretation"
      originalBasis := "Adjustment reduces Elovainio's estimate from 1.73 to 1.26. Volunteer selection, possible mediation and reuse of UK Biobank preclude treating these as independent trials of contact."
      formalParameterTag := "connection.uk_biobank.overlapping_cohort"
      isContested := true }

  , { readingId := "R.EMPM.GINGES_FALK.NONFUNGIBLE_PREFS.2018.TRADEOFF_REFUSAL"
      sourceId := "SRC.EMPM.GINGES_FALK.NONFUNGIBLE_PREFS.2018"
      label := "Some respondents reject material tradeoffs over particular values"
      originalBasis := "Forty-six percent of settlers rejected surrendering land regardless of benefit. The broader preference survey also documents substantial within-country variation."
      formalParameterTag := "allocation.preferences.tradeoff_refusal"
      isContested := false }

  , { readingId := "R.EMPM.GINGES_FALK.NONFUNGIBLE_PREFS.2018.ELICITATION_SCOPE"
      sourceId := "SRC.EMPM.GINGES_FALK.NONFUNGIBLE_PREFS.2018"
      label := "The two surveys elicit different judgments"
      originalBasis := "The Global Preferences Survey measures traits including altruism and reciprocity. It supplies no population rate of sacred-value refusal, and a stated refusal alone cannot fix a universally binding allocation rule."
      formalParameterTag := "allocation.preferences.elicitation_scope"
      isContested := true }

  , { readingId := "R.EMPM.ZHANG.CAMBRIAN_PARASITE.2020.BIOMASS_COST"
      sourceId := "SRC.EMPM.ZHANG.CAMBRIAN_PARASITE.2020"
      label := "Encrusted hosts have lower estimated biomass"
      originalBasis := "The estimated mean is 26.08 percent lower for encrusted hosts. Tube orientation is consistent with interception of the host's food."
      formalParameterTag := "ecology.cambrian_hosts.biomass_cost"
      isContested := false }

  , { readingId := "R.EMPM.ZHANG.CAMBRIAN_PARASITE.2020.PRESERVATION"
      sourceId := "SRC.EMPM.ZHANG.CAMBRIAN_PARASITE.2020"
      label := "A fitness proxy leaves the host's experience open"
      originalBasis := "Preserved shells permit a size-based biomass estimate. They give no direct measure of nutrition over time, subjective distress or the earliest origin of parasitism."
      formalParameterTag := "ecology.cambrian_hosts.preservation"
      isContested := true }

  , { readingId := "R.EMPM.DEBAETS.PHANEROZOIC_PARASITISM.2021.ERA_PREVALENCE"
      sourceId := "SRC.EMPM.DEBAETS.PHANEROZOIC_PARASITISM.2021"
      label := "Parasitism is visible in host samples across three eras"
      originalBasis := "Median prevalence was 5 percent in Paleozoic samples, 4 percent in Mesozoic samples and 10 percent in Cenozoic samples."
      formalParameterTag := "ecology.fossil_parasitism.era_prevalence"
      isContested := false }

  , { readingId := "R.EMPM.DEBAETS.PHANEROZOIC_PARASITISM.2021.SAMPLING"
      sourceId := "SRC.EMPM.DEBAETS.PHANEROZOIC_PARASITISM.2021"
      label := "A sample mean weights fossil assemblages differently from hosts"
      originalBasis := "The mean of sample prevalences is 16 percent and their median is 6 percent. Sample selection, preservation and the minimum specimen count affect which interactions contribute."
      formalParameterTag := "ecology.fossil_parasitism.sampling"
      isContested := true }

  , { readingId := "R.EMPM.MUSCENTE.PBDB_EXTINCTIONS.2022.GENUS_LOSS"
      sourceId := "SRC.EMPM.MUSCENTE.PBDB_EXTINCTIONS.2022"
      label := "The five boundaries show substantial marine genus losses"
      originalBasis := "The estimated genus losses range from 42 percent at the end-Cretaceous to 75 percent at the end-Permian. Each estimate carries its own sampling interval."
      formalParameterTag := "ecology.extinction.genus_loss"
      isContested := false }

  , { readingId := "R.EMPM.MUSCENTE.PBDB_EXTINCTIONS.2022.AGGREGATION"
      sourceId := "SRC.EMPM.MUSCENTE.PBDB_EXTINCTIONS.2022"
      label := "Community disappearance and genus extinction use different units"
      originalBasis := "The 84 percent end-Permian estimate describes communities and the 75 percent estimate describes genera. Neither counts individual animal deaths."
      formalParameterTag := "ecology.extinction.aggregation"
      isContested := true }

  , { readingId := "R.EMPM.FAN.CAMBRIAN_TRIASSIC_DIVERSITY.2020.RESOLUTION"
      sourceId := "SRC.EMPM.FAN.CAMBRIAN_TRIASSIC_DIVERSITY.2020"
      label := "Correlating many sections resolves changes within geological stages"
      originalBasis := "The composite chronology has a reported imputed resolution of 26.0 thousand years with a spread of 14.9 thousand years."
      formalParameterTag := "ecology.stratigraphy.resolution"
      isContested := false }

  , { readingId := "R.EMPM.FAN.CAMBRIAN_TRIASSIC_DIVERSITY.2020.DATING_LIMITS"
      sourceId := "SRC.EMPM.FAN.CAMBRIAN_TRIASSIC_DIVERSITY.2020"
      label := "Composite resolution does not date every occurrence to that precision"
      originalBasis := "Ranges come from sampled sections and their relative order is optimized. Local gaps, correlation and geographic coverage affect the reconstructed curve."
      formalParameterTag := "ecology.stratigraphy.dating_limits"
      isContested := true }

  , { readingId := "R.EMPM.CARLISLE_DURBIN.METAZOA_CLOCKS.2026.EARLY_ORIGIN"
      sourceId := "SRC.EMPM.CARLISLE_DURBIN.METAZOA_CLOCKS.2026"
      label := "Both clock analyses place crown animals deep in the Precambrian"
      originalBasis := "Carlisle's calibrated range is 593.4 to 613.2 Ma. Durbin's calibration favors an older range of about 700 to 800 Ma."
      formalParameterTag := "ecology.metazoan_clocks.early_origin"
      isContested := false }

  , { readingId := "R.EMPM.CARLISLE_DURBIN.METAZOA_CLOCKS.2026.CALIBRATION"
      sourceId := "SRC.EMPM.CARLISLE_DURBIN.METAZOA_CLOCKS.2026"
      label := "The position of fossil maximum bounds changes the inferred age"
      originalBasis := "Changing assumptions about preservation alters the allowed divergence times. Joining the two spans would erase the competing assumptions and would have no common confidence level."
      formalParameterTag := "ecology.metazoan_clocks.calibration"
      isContested := true }

  , { readingId := "R.EMPM.SNEDDON_ELWOOD_GIBBONS.NOCICEPTION.BEHAVIORAL_MODULATION"
      sourceId := "SRC.EMPM.SNEDDON_ELWOOD_GIBBONS.NOCICEPTION"
      label := "An analgesic, shell shock and feeder heat alter observable responses"
      originalBasis := "Trout rocking falls with morphine, 14 of 55 shocked crabs evacuate their shells and bees make fewer visits to heated feeders at equal reward."
      formalParameterTag := "welfare.nociception.behavioral_modulation"
      isContested := false }

  , { readingId := "R.EMPM.SNEDDON_ELWOOD_GIBBONS.NOCICEPTION.SUBJECTIVE_INTENSITY"
      sourceId := "SRC.EMPM.SNEDDON_ELWOOD_GIBBONS.NOCICEPTION"
      label := "The three assays measure different behavioral responses"
      originalBasis := "A rate per minute, a fraction of animals and a fraction of feeding events have different denominators. None supplies a common scale for pain intensity across species."
      formalParameterTag := "welfare.nociception.subjective_intensity"
      isContested := true }

  , { readingId := "R.EMPM.SLEGERS_FORSETH.WELFARE_HARM.2025.OBSERVED_HARM"
      sourceId := "SRC.EMPM.SLEGERS_FORSETH.WELFARE_HARM.2025"
      label := "Production systems differ in measurable lesion burden"
      originalBasis := "Conventional Dutch flocks have higher mean footpad scores. In Norway, severe lesions are more prevalent in Ross than Hubbard birds."
      formalParameterTag := "welfare.broilers.observed_harm"
      isContested := false }

  , { readingId := "R.EMPM.SLEGERS_FORSETH.WELFARE_HARM.2025.EXPOSURE_BUNDLE"
      sourceId := "SRC.EMPM.SLEGERS_FORSETH.WELFARE_HARM.2025"
      label := "Hybrid and management conditions vary together"
      originalBasis := "The modeled Norwegian relative risk conditions on weather. The Dutch contrast also includes density and management, so the observed differences cannot be attributed to breed alone."
      formalParameterTag := "welfare.broilers.exposure_bundle"
      isContested := true }

  , { readingId := "R.EMPM.GREENSPOON_MORA.BIODIVERSITY.2023.COMPOSITION"
      sourceId := "SRC.EMPM.GREENSPOON_MORA.BIODIVERSITY.2023"
      label := "Standing mammal mass and predicted animal richness describe different scales"
      originalBasis := "Estimated livestock wet mass is about 630 million tons against 20 million tons for wild land mammals. Mora estimates 7.77 million animal species worldwide."
      formalParameterTag := "ecology.biosphere.composition"
      isContested := false }

  , { readingId := "R.EMPM.GREENSPOON_MORA.BIODIVERSITY.2023.UNIT_BOUNDARY"
      sourceId := "SRC.EMPM.GREENSPOON_MORA.BIODIVERSITY.2023"
      label := "Mass and species counts weight living things differently"
      originalBasis := "A few large species can dominate mass. Species richness gives equal weight per species, and neither measure determines the number or experience of individual animals."
      formalParameterTag := "ecology.biosphere.unit_boundary"
      isContested := true }

  , { readingId := "R.EMPM.ACT_DR6.COSMOLOGY.2025.PROBE_COMBINATION"
      sourceId := "SRC.EMPM.ACT_DR6.COSMOLOGY.2025"
      label := "Adding lensing and BAO narrows the reported Hubble interval"
      originalBasis := "ACT with the optical-depth constraint gives 66.11 ± 0.79 km/s/Mpc. The Planck, ACT, lensing and DR2 combination gives 68.43 ± 0.27."
      formalParameterTag := "cosmology.act.probe_combination"
      isContested := false }

  , { readingId := "R.EMPM.ACT_DR6.COSMOLOGY.2025.SHARED_OBSERVATIONS"
      sourceId := "SRC.EMPM.ACT_DR6.COSMOLOGY.2025"
      label := "These fits reuse sky measurements"
      originalBasis := "The fits assume the same background model and share spectra and other data. Counting the four estimates as independent would overstate precision."
      formalParameterTag := "cosmology.act.shared_observations"
      isContested := true }

  , { readingId := "R.EMPM.SPT3G_D1.COSMOLOGY.2026.COMBINED_FIT"
      sourceId := "SRC.EMPM.SPT3G_D1.COSMOLOGY.2026"
      label := "The joint CMB fit yields a narrower rate interval"
      originalBasis := "SPT alone gives 66.66 ± 0.60 km/s/Mpc and the combined SPT, ACT and Planck fit gives 67.19 ± 0.38."
      formalParameterTag := "cosmology.spt.combined_fit"
      isContested := false }

  , { readingId := "R.EMPM.SPT3G_D1.COSMOLOGY.2026.COMMON_INPUT"
      sourceId := "SRC.EMPM.SPT3G_D1.COSMOLOGY.2026"
      label := "The combined result is conditional on shared cosmological inputs"
      originalBasis := "The joint fit contains the SPT measurements and overlaps ACT-based analyses. Instrument differences and common cosmological assumptions affect comparisons."
      formalParameterTag := "cosmology.spt.common_input"
      isContested := true }

  , { readingId := "R.EMPM.TDCOSMO.LENSING_H0.2025.LENS_SCALE"
      sourceId := "SRC.EMPM.TDCOSMO.LENSING_H0.2025"
      label := "Quasar delays support a separate expansion-rate constraint"
      originalBasis := "The lenses-alone point estimate is 73.7 km/s/Mpc. Adding the external lens samples with Pantheon+ gives 74.3, with asymmetric uncertainty."
      formalParameterTag := "cosmology.lensing.lens_scale"
      isContested := false }

  , { readingId := "R.EMPM.TDCOSMO.LENSING_H0.2025.POPULATION_MODEL"
      sourceId := "SRC.EMPM.TDCOSMO.LENSING_H0.2025"
      label := "Deflector and matter-density constraints shift the inference"
      originalBasis := "The Pantheon+ fit gives 71.6 km/s/Mpc from the same time-delay sample. Sensitivity to the external populations prevents treating these fits as three independent observations."
      formalParameterTag := "cosmology.lensing.population_model"
      isContested := true }

  , { readingId := "R.EMPM.STORZ_GOOGLE.QUANTUM_EXPERIMENTS.2025.OBSERVED_PERFORMANCE"
      sourceId := "SRC.EMPM.STORZ_GOOGLE.QUANTUM_EXPERIMENTS.2025"
      label := "The experiments quantify both a Bell violation and error suppression"
      originalBasis := "Storz measures a CHSH value above two. In a separate memory experiment the reported suppression factor exceeds two per two-unit increase in code distance."
      formalParameterTag := "physics.quantum_experiments.observed_performance"
      isContested := false }

  , { readingId := "R.EMPM.STORZ_GOOGLE.QUANTUM_EXPERIMENTS.2025.PROTOCOL_SCOPE"
      sourceId := "SRC.EMPM.STORZ_GOOGLE.QUANTUM_EXPERIMENTS.2025"
      label := "Each result is conditional on its own physical protocol"
      originalBasis := "The Bell statistic tests a correlation bound. The logical error rate belongs to one code, noise regime and cycle definition. Neither number converts to the other."
      formalParameterTag := "physics.quantum_experiments.protocol_scope"
      isContested := true }

  , { readingId := "R.EMPM.PEW.GLOBAL_RELIGION.2025.AFFILIATION_DISTRIBUTION"
      sourceId := "SRC.EMPM.PEW.GLOBAL_RELIGION.2025"
      label := "Global affiliation and afterlife belief have measurable distributions"
      originalBasis := "In 2020 the unaffiliated comprised 24.2 percent of the world's population and 67.1 percent of that group lived in China. The separate survey's median country share affirming afterlife belief was 64 percent."
      formalParameterTag := "demography.pew.affiliation_distribution"
      isContested := false }

  , { readingId := "R.EMPM.PEW.GLOBAL_RELIGION.2025.DIFFERENT_QUESTIONS"
      sourceId := "SRC.EMPM.PEW.GLOBAL_RELIGION.2025"
      label := "The affiliation and belief measures have different denominators"
      originalBasis := "Affiliation is a demographic category. The afterlife item weights countries equally in its median and asks a different question. Neither measure identifies a respondent's reasons for disbelief."
      formalParameterTag := "demography.pew.different_questions"
      isContested := true }

  , { readingId := "R.EMPM.WVS7.EVS_JOINT.2024.ITEM_DISTINCTIONS"
      sourceId := "SRC.EMPM.WVS7.EVS_JOINT.2024"
      label := "Belief, identity and affiliation yield different response shares"
      originalBasis := "Wave 7 records 19.1 percent answering no to belief in God, 8.9 percent self-describing as atheist and 24.2 percent reporting no denomination."
      formalParameterTag := "demography.values_surveys.item_distinctions"
      isContested := false }

  , { readingId := "R.EMPM.WVS7.EVS_JOINT.2024.JOINT_RELEASE"
      sourceId := "SRC.EMPM.WVS7.EVS_JOINT.2024"
      label := "The joint release includes the Wave 7 participants"
      originalBasis := "Adding both release totals would duplicate respondents. Item wording, nonresponse and survey coverage also limit comparisons with global population shares."
      formalParameterTag := "demography.values_surveys.joint_release"
      isContested := true }

  , { readingId := "R.EMPM.PHILPAPERS_GERVAIS.NONBELIEF.2023.ELICITATION"
      sourceId := "SRC.EMPM.PHILPAPERS_GERVAIS.NONBELIEF.2023"
      label := "Estimates of disbelief vary across samples and question formats"
      originalBasis := "Among eligible philosophers 1,185 selected atheism. In the US surveys the indirect estimate was 26 percent and the direct estimate 17 percent."
      formalParameterTag := "demography.nonbelief.elicitation"
      isContested := false }

  , { readingId := "R.EMPM.PHILPAPERS_GERVAIS.NONBELIEF.2023.MEASUREMENT_BIAS"
      sourceId := "SRC.EMPM.PHILPAPERS_GERVAIS.NONBELIEF.2023"
      label := "The impossible-item control also produces a positive estimate"
      originalBasis := "The unmatched-count control difference was 0.340. This complicates a literal reading of the indirect estimate, while the professional survey has its own distinct sampling frame."
      formalParameterTag := "demography.nonbelief.measurement_bias"
      isContested := true }

  , { readingId := "R.EMPM.STOLTENBORGH_MATHEWS_ONS.CSA_POPULATION.POPULATION_BURDEN"
      sourceId := "SRC.EMPM.STOLTENBORGH_MATHEWS_ONS.CSA_POPULATION"
      label := "Surveys in different settings document childhood sexual abuse"
      originalBasis := "Australian respondents give a weighted prevalence of 28.5 percent. The England and Wales estimates are 13.9 percent among women and 4.1 percent among men."
      formalParameterTag := "safeguarding.population.population_burden"
      isContested := false }

  , { readingId := "R.EMPM.STOLTENBORGH_MATHEWS_ONS.CSA_POPULATION.ASCERTAINMENT"
      sourceId := "SRC.EMPM.STOLTENBORGH_MATHEWS_ONS.CSA_POPULATION"
      label := "Survey coverage and disclosure affect comparisons"
      originalBasis := "Question wording, age, recall and participation vary. The meta-analysis's full sample includes informants, and the CSEW base covers several abuse items. Neither is the denominator for every estimate."
      formalParameterTag := "safeguarding.population.ascertainment"
      isContested := true }

  , { readingId := "R.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R.DOCUMENTED_ALLEGATIONS"
      sourceId := "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R"
      label := "Records from three jurisdictions identify allegations involving clergy"
      originalBasis := "Recorded shares are around four percent in the US and Germany. Australia's unweighted 507/9025 becomes 7.0 percent under ministry-duration weighting."
      formalParameterTag := "safeguarding.institutions.documented_allegations"
      isContested := false }

  , { readingId := "R.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R.RISK_DISCRIMINATION"
      sourceId := "SRC.EMPM.JOHNJAY_MHG_HELMUS.CLERGY_STATIC99R"
      label := "Allegation prevalence and predictive discrimination answer separate questions"
      originalBasis := "The records depend on reporting and retention. Static-99R's AUC of 0.689 measures how well scores rank outcomes in assessed samples. It gives no individual probability from an allegation."
      formalParameterTag := "safeguarding.institutions.risk_discrimination"
      isContested := true }

  , { readingId := "R.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL.COVERT_RESPONSE"
      sourceId := "SRC.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL"
      label := "Some patients show command-following through brain activity"
      originalBasis := "Claassen detected activation in 16 of 104 patients and Monti found willful modulation in five of 54. In the ICU cohort the positive group more often reached the functional endpoint."
      formalParameterTag := "consciousness.command_following.covert_response"
      isContested := false }

  , { readingId := "R.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL.TEST_SENSITIVITY"
      sourceId := "SRC.EMPM.CLAASSEN_KONDZIELLA.CMD_POOL"
      label := "A negative response has several possible causes"
      originalBasis := "EEG and fMRI tasks require comprehension and sustained performance. Differences in referral, timing and follow-up limit both prevalence comparisons and individual prognosis."
      formalParameterTag := "consciousness.command_following.test_sensitivity"
      isContested := true }

  , { readingId := "R.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT.CONTEXT_EFFECTS"
      sourceId := "SRC.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT"
      label := "User challenges and training contexts affect model behavior"
      originalBasis := "Correct-to-incorrect switching after a challenge ranges from 20.8 to 79.4 percent across the models shown. Classified alignment-faking scratchpads rise from 11.9 to 78.4 percent after training in Greenblatt's setting."
      formalParameterTag := "ai.model_behavior.context_effects"
      isContested := false }

  , { readingId := "R.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT.ENDPOINT_SCOPE"
      sourceId := "SRC.EMPM.CHENG_SHARMA_GREENBLATT.AI_ALIGNMENT"
      label := "Affirmation, switching, scratchpad labels and factual errors have distinct denominators"
      originalBasis := "Cheng's 49 percent is a relative increase in affirmation. Sharma conditions on initially correct answers, Greenblatt uses a classifier in a constructed context, and SimpleQA measures short-form factuality."
      formalParameterTag := "ai.model_behavior.endpoint_scope"
      isContested := true }

  , { readingId := "R.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026.REPLICATION_RESULTS"
      sourceId := "SRC.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026"
      label := "Replication depends on the result and the success criterion"
      originalBasis := "Tyner finds same-pattern significance for 151 of 274 claims. Errington finds 51 of 112 eligible effects meet at least three of five criteria."
      formalParameterTag := "science.replicability.replication_results"
      isContested := false }

  , { readingId := "R.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026.DEFINITION_SENSITIVITY"
      sourceId := "SRC.EMPM.TYNER_ERRINGTON.REPLICABILITY.2026"
      label := "A replication fraction depends on selection and scoring"
      originalBasis := "Tyner's 13 definitions yield 28.6 to 74.8 percent from the same project. Errington's effects are clustered within experiments and papers. These fractions have different units of analysis."
      formalParameterTag := "science.replicability.definition_sensitivity"
      isContested := true }

  , { readingId := "R.EMPM.WMO_SOFI_PIP_NISVS.GLOBAL_WELLBEING.2026.POPULATION_BURDENS"
      sourceId := "SRC.EMPM.WMO_SOFI_PIP_NISVS.GLOBAL_WELLBEING.2026"
      label := "The releases quantify specific dimensions of material and personal harm"
      originalBasis := "FAO estimates 645 million undernourished people. US students reporting persistent sadness also report unmet counseling need at a rate of 28.8 percent."
      formalParameterTag := "wellbeing.indicators.population_burdens"
      isContested := false }

  , { readingId := "R.EMPM.WMO_SOFI_PIP_NISVS.GLOBAL_WELLBEING.2026.POPULATION_SCOPE"
      sourceId := "SRC.EMPM.WMO_SOFI_PIP_NISVS.GLOBAL_WELLBEING.2026"
      label := "The observation years, populations and units differ across indicators"
      originalBasis := "Global temperatures, poverty and hunger describe different processes. Adult partner violence and student distress come from separate US surveys. No shared individual denominator supports a combined harm rate."
      formalParameterTag := "wellbeing.indicators.population_scope"
      isContested := true }

  , { readingId := "R.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021.COMPANION_SELF_REPORTS"
      sourceId := "SRC.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021"
      label := "Some respondents said a companion witnessed the experience"
      originalBasis := "Of respondents answering the item, 36.4 percent reported having company. Of that subgroup, 21.0 percent said a companion also witnessed the experience."
      formalParameterTag := "bereavement.adc.companion_self_reports"
      isContested := false }

  , { readingId := "R.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021.PURPOSIVE_SELF_SELECTION_LIMIT"
      sourceId := "SRC.EMPM.ELSAESSER.BEREAVEMENT_ADC.2021"
      label := "Self-selection and companion verification limit population inference"
      originalBasis := "The survey recruited people who reported an ADC and recorded each respondent's account. Estimating a verified population rate would also require information on selection and independent accounts from companions."
      formalParameterTag := "bereavement.adc.purposive_self_selection_limit"
      isContested := true } ]

theorem empiricalMultiStudySources_count : empiricalMultiStudySources.length = 49 := by decide

theorem empiricalMultiStudyReadings_count : empiricalMultiStudyReadings.length = 98 := by decide

theorem empiricalMultiStudySources_valid :
    sourceIdsValid empiricalMultiStudySources = true := by decide +kernel

theorem empiricalMultiStudyReadings_valid :
    readingsValid empiricalMultiStudySources empiricalMultiStudyReadings = true := by decide +kernel

/-- The endpoints are ordered and each populated point lies between them. -/
theorem empiricalMultiStudySources_bounds_ordered :
    allIntervalsValid empiricalMultiStudySources = true := by decide +kernel

end DDF.Sources
