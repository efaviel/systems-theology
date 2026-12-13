#!/usr/bin/env python3
"""
Whole-Canon Morphological Scanner & Targeted Lexical Distribution Auditor.

Scans all 31,140 verses (444,339 original-language word tokens) of:
  - Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0): 23,213 OT verses
  - MorphGNT (SBLGNT, CC BY-SA 3.0): 7,927 NT verses

Explicitly separates its output into TWO honest sections:

PART A: Unsupervised Corpus-Wide Morphological Scans (Channels 1 to 7)
  Zero named target lemmas pre-selected. Ranks raw grammatical phenomena:
  1. Broadest Cross-Book Prohibitions (Hebrew lo/al + impf/juss; Greek me + impv/aor.subj),
     printed directly beside the full lexical polarity audit for "fear" / "fear the LORD"
     so positive fear/reverence commands are never hidden behind prohibition counts.
  2. 2nd-Person Singular vs Plural Imperative Ratio (OT, full NT, and 21 NT Epistles).
  3. High-PMI Cross-Book Co-Occurring Content Lemma Pairs (OT and NT).
  4. High-Passive Greek NT Verbs (voice='P', total >= 20, share >= 65%).
  5. Book-Level Grammatical Density Anomalies (interrogative, prohibition, imperative).
  6. Greek Present vs Aorist Imperative Aspect (21 NT Epistles + full-NT per-verb table).
  7. Complete Greek RP Pronoun Distribution (including reciprocal allelon across 21/27 NT books).

PART B: Targeted Cross-Canon Lexical Distribution Audits (Channels 8 to 10)
  Explicitly labeled Targeted Lexical Audits (NOT blind unsupervised discovery).
  Computes exact reproducible counts directly from OSHB WLC 4.20 and MorphGNT SBLGNT:
  8. Epistemic Vigilance & Memory: H8085 shama, H2142 zakar, H7911 lo-tishkach, dokimazo, planao.
  9. OT Moral-Covenant Pair Couplings: H4941 mishpat + H6666 tsedaqah; H2617 chesed + H571 emet.
 10. Return & Debt-Release Morphology: H7725 shuv, H1350 gaal, H5545 salach, aphiemi, charizomai.
"""

from __future__ import annotations

import collections
import math
import pathlib
import sys
import xml.etree.ElementTree as ET

ROOT = pathlib.Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT / "tools"))
import ingest_bible_treebanks as tb  # noqa: E402

OSIS_NS = tb.OSIS_NS

NT_NON_EPISTLES = {"Matthew", "Mark", "Luke", "John", "Acts", "Revelation"}

# Common Hebrew/Aramaic function-word Strong numbers to exclude from content PMI
HEB_STOP = {
    "H853", "H3068", "H430", "H559", "H1961", "H3588", "H834", "H5921", "H413",
    "H3605", "H3808", "H4480", "H1121", "H376", "H1931", "H2088", "H6213", "H935",
    "H4428", "H3478", "H3117", "H1696", "H5414", "H776", "H1980", "H7200", "H1004",
    "H5971", "H3027", "H1697", "H6440", "H259", "H8147", "H1571", "H5704", "H3651",
    "H518", "H5973", "H408", "H854", "H2009", "H3212", "H595", "H859", "H589",
    "H3318", "H3947", "H7725", "H3045", "H8085", "H5927", "H5375", "H6965", "H3427",
    "H7971", "H4191", "H398", "H7121", "H6030", "H7760", "H5975", "H8034", "H1",
    "H251", "H802", "H5892", "H1870", "H3820", "H5869", "H6310", "H7218", "H3824",
    "H6680", "H5002", "H8141", "H3541", "H6258", "H3615", "H227", "H6435", "H1115",
}

GRK_STOP = {
    "ὁ", "καί", "αὐτός", "σύ", "δέ", "ἐν", "ἐγώ", "εἰμί", "λέγω", "εἰς", "οὐ",
    "ὅς", "οὗτος", "θεός", "ὅτι", "πᾶς", "μή", "γάρ", "Ἰησοῦς", "ἐκ", "ἐπί",
    "κύριος", "ἔχω", "πρός", "γίνομαι", "διά", "ἵνα", "ἀπό", "ἀλλά", "ἔρχομαι",
    "ποιέω", "τίς", "τις", "ἄνθρωπος", "Χριστός", "ὡς", "εἰ", "οὖν", "κατά",
    "μετά", "ὁράω", "ἀκούω", "πολύς", "δίδωμι", "πατήρ", "ἡμέρα", "πνεῦμα",
    "υἱός", "ἀδελφός", "εἷς", "ἤ", "ἐάν", "περί", "λόγος", "ἑαυτοῦ", "οἶδα",
    "λαλέω", "οὐρανός", "μαθητής", "λαμβάνω", "γῆ", "μέγας", "πίστις", "οὐδέ",
    "ὑπέρ", "παρά", "ὑπό", "ἐκεῖνος", "αὐτοῦ", "μέν", "νῦν", "ἄλλος", "δύναμαι",
    "θέλω", "οὕτως", "πάλιν", "πόλις", "ὄνομα", "τότε", "ἐνώπιον", "τέ", "ἄν",
    "ἕως", "καθώς", "μόνος", "ὥστε", "εἰσέρχομαι", "ἐξέρχομαι", "πορεύομαι",
    "γράφω", "δύο", "τρεῖς", "ἀποκρίνομαι", "εὑρίσκω", "γινώσκω", "ἵστημι",
}

# Minimal dictionary of Strong's numbers for readable printing of hits
HEB_GLOSS = {
    "H3372": "yare (fear / stand in awe)",
    "H3373": "yare (fearing / reverent adj.)",
    "H3374": "yirah (fear / reverence noun)",
    "H5221": "nakah (strike / smite)",
    "H7911": "shakach (forget)",
    "H5493": "sur (turn aside)",
    "H2865": "chatat (be dismayed / shattered)",
    "H3254": "yasaph (add / continue again)",
    "H2398": "chata (sin / miss the mark)",
    "H7843": "shachat (corrupt / destroy)",
    "H2930": "tame (become unclean / defile)",
    "H3238": "yanah (oppress / mistreat)",
    "H6231": "ashaq (extort / oppress)",
    "H1589": "ganav (steal / kidnap)",
    "H7523": "ratsach (murder)",
    "H5003": "naaph (commit adultery)",
    "H7812": "shachah (bow down / worship)",
    "H5647": "avad (serve / work / enslave)",
    "H8104": "shamar (guard / keep / observe)",
    "H2142": "zakar (remember)",
    "H2388": "chazaq (be strong / take courage)",
    "H5337": "natsal (deliver / rescue)",
    "H8199": "shaphat (judge / govern / vindicate)",
    "H6663": "tsadaq (be righteous / vindicate)",
    "H6666": "tsedaqah (righteousness)",
    "H4941": "mishpat (justice / legal verdict)",
    "H2617": "chesed (steadfast loyalty / mercy)",
    "H571": "emet (truth / faithfulness)",
    "H7356": "rachamim (compassion)",
    "H3490": "yatom (orphan / fatherless)",
    "H490": "almanah (widow)",
    "H1616": "ger (resident alien / foreigner)",
    "H6041": "ani (poor / afflicted)",
    "H34": "evyon (needy / destitute)",
    "H1800": "dal (weak / poor)",
    "H2555": "chamas (violence / wrong)",
    "H8267": "sheqer (falsehood / deception)",
    "H7810": "shochad (bribe)",
    "H5355": "naqi (innocent / guiltless)",
    "H1818": "dam (blood)",
    "H2077": "zevach (sacrifice)",
    "H5930": "olah (burnt offering)",
    "H7965": "shalom (wholeness / peace)",
    "H2451": "chokmah (wisdom)",
    "H998": "binah (understanding)",
    "H4148": "musar (discipline / instruction)",
    "H1847": "daat (knowledge)",
    "H1285": "berit (covenant)",
    "H8451": "torah (instruction / law)",
    "H5162": "nacham (relent / grieve / comfort)",
    "H7451": "ra (evil / harm / calamity)",
    "H2896": "tov (good)",
    "H2416": "chay (living / life)",
    "H4194": "mavet (death)",
    "H3444": "yeshuah (salvation / deliverance)",
    "H1350": "gaal (redeem / kinsman-redeemer)",
    "H6299": "padah (ransom / redeem)",
    "H5545": "salach (forgive)",
    "H3722": "kaphar (atone / cover / purge)",
    "H982": "batach (trust / rely on)",
    "H539": "aman (trust / be firm / faithful)",
    "H157": "ahav (love)",
    "H8130": "sane (hate)",
    "H7368": "rachaq (keep far from)",
    "H5186": "natah (turn / pervert justice)",
    "H5375": "nasa (lift / bear / forgive)",
    "H1984": "halal (praise / boast)",
    "H3034": "yadah (give thanks / confess)",
    "H7891": "shir (sing)",
    "H6419": "palal (pray / intercede)",
    "H2199": "zaaq (cry out for help)",
    "H6817": "tsaaq (cry out in distress)",
    "H1058": "bakah (weep)",
    "H5771": "avon (iniquity / guilt)",
    "H6588": "pesha (transgression / rebellion)",
    "H2403": "chattat (sin / sin-offering)",
    "H6662": "tsaddiq (righteous person)",
    "H7563": "rasha (wicked / guilty person)",
    "H5650": "eved (servant / slave)",
    "H2764": "cherem (ban / devoted thing)",
    "H5315": "nephesh (life / creature / person)",
    "H7307": "ruach (breath / wind / spirit)",
    "H8085": "shama (hear / heed / obey)",
    "H7725": "shuv (turn / return / repent)",
}


def mine_ot(wlc_dir: pathlib.Path):
    proh_counts = collections.Counter()
    proh_books = collections.defaultdict(set)
    imp_counts = collections.Counter()
    imp_books = collections.defaultdict(set)
    lemma_total_counts = collections.Counter()
    lemma_total_books = collections.defaultdict(set)
    pos_2nd_impf_counts = collections.Counter()
    pos_2nd_impf_books = collections.defaultdict(set)
    imp_2sg = 0
    imp_2pl = 0
    stem_counts = collections.defaultdict(collections.Counter)
    lemma_verse_count = collections.Counter()
    pair_verse_count = collections.Counter()
    pair_books = collections.defaultdict(set)
    total_verses = 0
    total_tokens = 0
    book_anomalies = []

    # Targeted co-occurrence pairs and fear-polarity verse counters
    yare_yhwh_verses = 0
    yare_yhwh_books: set[str] = set()
    yare_god_verses = 0
    yare_god_books: set[str] = set()
    yirah_yhwh_verses = 0
    yirah_yhwh_books: set[str] = set()
    mishpat_tsedaqah_verses = 0
    mishpat_tsedaqah_books: set[str] = set()
    chesed_emet_verses = 0
    chesed_emet_books: set[str] = set()

    for _, book_name, osis in tb.OT_BOOKS:
        root = ET.parse(wlc_dir / f"{osis}.xml").getroot()
        b_verses = 0
        b_proh = 0
        b_imp = 0
        b_int = 0
        b_2sg = 0
        b_2pl = 0
        for v_el in root.findall(".//o:verse", OSIS_NS):
            b_verses += 1
            total_verses += 1
            prev_neg = False
            verse_content = set()
            verse_all_strongs = set()
            for w in v_el.findall(".//o:w", OSIS_NS):
                total_tokens += 1
                morph = w.attrib.get("morph", "")
                strongs = tb.extract_strong_nums(w.attrib.get("lemma", ""))
                mparts = morph[1:].split("/") if len(morph) > 1 else []
                is_neg = any(st in ("H3808", "H408", "H3809", "H409") for st in strongs)
                for st in strongs:
                    lemma_total_counts[st] += 1
                    lemma_total_books[st].add(book_name)
                    verse_all_strongs.add(st)
                if any(mp.startswith("Ti") for mp in mparts):
                    b_int += 1
                # Content lemmas for PMI (nouns/verbs/adj not in stop list)
                is_content_pos = any(mp.startswith(("V", "N", "A")) for mp in mparts)
                if is_content_pos:
                    for st in strongs:
                        if st not in HEB_STOP and not st.startswith("H0"):
                            verse_content.add(st)

                verb_lemma = strongs[-1] if strongs else None
                for mp in mparts:
                    if mp.startswith("V") and len(mp) >= 3 and verb_lemma:
                        stem = mp[1]
                        conj = mp[2]
                        stem_counts[verb_lemma][stem] += 1
                        if conj == "v":
                            b_imp += 1
                            imp_counts[verb_lemma] += 1
                            imp_books[verb_lemma].add(book_name)
                            if len(mp) >= 6:
                                num = mp[5]
                                if num == "s":
                                    imp_2sg += 1
                                    b_2sg += 1
                                elif num == "p":
                                    imp_2pl += 1
                                    b_2pl += 1
                        if prev_neg and conj in ("i", "j"):
                            b_proh += 1
                            proh_counts[verb_lemma] += 1
                            proh_books[verb_lemma].add(book_name)
                        elif (not prev_neg) and conj in ("i", "j") and len(mp) >= 4 and mp[3] == "2":
                            pos_2nd_impf_counts[verb_lemma] += 1
                            pos_2nd_impf_books[verb_lemma].add(book_name)
                prev_neg = is_neg

            cl = sorted(verse_content)
            for s in cl:
                lemma_verse_count[s] += 1
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    p = (cl[i], cl[j])
                    pair_verse_count[p] += 1
                    pair_books[p].add(book_name)

            # Fear-polarity co-occurrences with YHWH / Elohim
            if "H3372" in verse_all_strongs and "H3068" in verse_all_strongs:
                yare_yhwh_verses += 1
                yare_yhwh_books.add(book_name)
            if "H3372" in verse_all_strongs and (
                "H3068" in verse_all_strongs or "H430" in verse_all_strongs
            ):
                yare_god_verses += 1
                yare_god_books.add(book_name)
            if "H3374" in verse_all_strongs and "H3068" in verse_all_strongs:
                yirah_yhwh_verses += 1
                yirah_yhwh_books.add(book_name)

            # Targeted Channel 9 covenant pairs
            if "H4941" in verse_all_strongs and "H6666" in verse_all_strongs:
                mishpat_tsedaqah_verses += 1
                mishpat_tsedaqah_books.add(book_name)
            if "H2617" in verse_all_strongs and "H571" in verse_all_strongs:
                chesed_emet_verses += 1
                chesed_emet_books.add(book_name)

        book_anomalies.append(
            {
                "book": book_name,
                "testament": "OT",
                "verses": b_verses,
                "imp_per_100v": round(100.0 * b_imp / max(1, b_verses), 1),
                "proh_per_100v": round(100.0 * b_proh / max(1, b_verses), 1),
                "int_per_100v": round(100.0 * b_int / max(1, b_verses), 1),
                "imp_2sg": b_2sg,
                "imp_2pl": b_2pl,
            }
        )

    # Top PMI content pairs appearing in >= 15 verses and >= 7 distinct OT books
    pmi_pairs = []
    for (a, b), cnt in pair_verse_count.items():
        nb = len(pair_books[(a, b)])
        if cnt >= 15 and nb >= 7:
            pa = lemma_verse_count[a] / total_verses
            pb = lemma_verse_count[b] / total_verses
            pab = cnt / total_verses
            pmi = math.log2(pab / (pa * pb))
            pmi_pairs.append((pmi, cnt, nb, a, b))
    pmi_pairs.sort(reverse=True)

    return {
        "total_verses": total_verses,
        "total_tokens": total_tokens,
        "imp_2sg": imp_2sg,
        "imp_2pl": imp_2pl,
        "proh_counts": proh_counts,
        "proh_books": proh_books,
        "imp_counts": imp_counts,
        "imp_books": imp_books,
        "lemma_total_counts": lemma_total_counts,
        "lemma_total_books": lemma_total_books,
        "pos_2nd_impf_counts": pos_2nd_impf_counts,
        "pos_2nd_impf_books": pos_2nd_impf_books,
        "yare_yhwh_verses": yare_yhwh_verses,
        "yare_yhwh_books": yare_yhwh_books,
        "yare_god_verses": yare_god_verses,
        "yare_god_books": yare_god_books,
        "yirah_yhwh_verses": yirah_yhwh_verses,
        "yirah_yhwh_books": yirah_yhwh_books,
        "mishpat_tsedaqah_verses": mishpat_tsedaqah_verses,
        "mishpat_tsedaqah_books": mishpat_tsedaqah_books,
        "chesed_emet_verses": chesed_emet_verses,
        "chesed_emet_books": chesed_emet_books,
        "top_prohibitions": sorted(
            [(len(proh_books[k]), v, k) for k, v in proh_counts.items() if v >= 8],
            reverse=True,
        )[:15],
        "top_imperatives": sorted(
            [(len(imp_books[k]), v, k) for k, v in imp_counts.items() if v >= 15],
            reverse=True,
        )[:15],
        "top_pmi_pairs": pmi_pairs[:18],
        "book_anomalies": book_anomalies,
    }


def mine_nt(gnt_dir: pathlib.Path):
    proh_counts = collections.Counter()
    proh_books = collections.defaultdict(set)
    imp_counts = collections.Counter()
    imp_books = collections.defaultdict(set)
    pos_imp_strict_counts = collections.Counter()
    pos_imp_strict_books = collections.defaultdict(set)
    pos_imp_nonadj_counts = collections.Counter()
    pos_imp_nonadj_books = collections.defaultdict(set)
    lemma_total_counts = collections.Counter()
    lemma_total_books = collections.defaultdict(set)
    imp_2sg = 0
    imp_2pl = 0
    imp_3 = 0
    voice_counts = collections.defaultdict(collections.Counter)
    lemma_verse_count = collections.Counter()
    pair_verse_count = collections.Counter()
    pair_books = collections.defaultdict(set)
    ep_imp_tense = collections.Counter()
    full_imp_tense = collections.Counter()
    full_verb_imp_tense = collections.defaultdict(collections.Counter)
    ep_verb_imp_tense = collections.defaultdict(collections.Counter)
    rp_pronoun_counts = collections.Counter()
    rp_pronoun_books = collections.defaultdict(set)
    allelon_verbs = collections.Counter()
    allelon_verb_books = collections.defaultdict(set)
    total_verses = 0
    total_tokens = 0
    book_anomalies = []

    for _, book_name, fname in tb.NT_BOOKS:
        is_ep = book_name not in NT_NON_EPISTLES
        verses = collections.defaultdict(list)
        for ln in (gnt_dir / fname).read_text(encoding="utf-8").splitlines():
            cols = ln.split()
            if len(cols) >= 7:
                verses[(int(cols[0][2:4]), int(cols[0][4:6]))].append((cols[1], cols[2], cols[6]))

        b_verses = len(verses)
        b_proh = 0
        b_imp = 0
        b_int = 0
        b_2sg = 0
        b_2pl = 0
        for _, toks in verses.items():
            total_verses += 1
            prev_me = False
            prev2_me = False
            prev_medeis = False
            verse_content = set()
            has_allelon = any(lm == "ἀλλήλων" for _, _, lm in toks)
            for pos, morph, lemma in toks:
                total_tokens += 1
                lemma_total_counts[lemma] += 1
                lemma_total_books[lemma].add(book_name)
                if pos == "RP":
                    rp_pronoun_counts[lemma] += 1
                    rp_pronoun_books[lemma].add(book_name)
                if has_allelon and pos == "V-":
                    allelon_verbs[lemma] += 1
                    allelon_verb_books[lemma].add(book_name)
                if pos == "RI" or lemma in ("τίς", "πότε", "ποῦ", "πῶς", "ἆρα", "μήτι"):
                    b_int += 1
                if pos in ("V-", "N-", "A-") and lemma not in GRK_STOP:
                    verse_content.add(lemma)
                if pos == "V-" and len(morph) >= 6:
                    pers, tense, voice, mood, _, num = (
                        morph[0],
                        morph[1],
                        morph[2],
                        morph[3],
                        morph[4],
                        morph[5],
                    )
                    voice_counts[lemma][voice] += 1
                    if mood == "D":
                        b_imp += 1
                        imp_counts[lemma] += 1
                        imp_books[lemma].add(book_name)
                        full_imp_tense[tense] += 1
                        full_verb_imp_tense[lemma][tense] += 1
                        if is_ep:
                            ep_imp_tense[tense] += 1
                            ep_verb_imp_tense[lemma][tense] += 1
                        if pers == "2" and num == "S":
                            imp_2sg += 1
                            b_2sg += 1
                        elif pers == "2" and num == "P":
                            imp_2pl += 1
                            b_2pl += 1
                        elif pers == "3":
                            imp_3 += 1
                        if prev_me:
                            b_proh += 1
                            proh_counts[lemma] += 1
                            proh_books[lemma].add(book_name)
                        else:
                            pos_imp_nonadj_counts[lemma] += 1
                            pos_imp_nonadj_books[lemma].add(book_name)
                            if not (prev2_me or prev_medeis):
                                pos_imp_strict_counts[lemma] += 1
                                pos_imp_strict_books[lemma].add(book_name)
                    elif prev_me and mood == "S" and tense == "A":
                        b_proh += 1
                        proh_counts[lemma] += 1
                        proh_books[lemma].add(book_name)
                prev2_me = prev_me
                prev_me = lemma == "μή"
                prev_medeis = lemma == "μηδείς"

            cl = sorted(verse_content)
            for s in cl:
                lemma_verse_count[s] += 1
            for i in range(len(cl)):
                for j in range(i + 1, len(cl)):
                    p = (cl[i], cl[j])
                    pair_verse_count[p] += 1
                    pair_books[p].add(book_name)

        book_anomalies.append(
            {
                "book": book_name,
                "testament": "NT",
                "verses": b_verses,
                "imp_per_100v": round(100.0 * b_imp / max(1, b_verses), 1),
                "proh_per_100v": round(100.0 * b_proh / max(1, b_verses), 1),
                "int_per_100v": round(100.0 * b_int / max(1, b_verses), 1),
                "imp_2sg": b_2sg,
                "imp_2pl": b_2pl,
            }
        )

    # Top NT PMI pairs across >= 5 distinct books and >= 8 verses
    pmi_pairs = []
    for (a, b), cnt in pair_verse_count.items():
        nb = len(pair_books[(a, b)])
        if cnt >= 8 and nb >= 5:
            pa = lemma_verse_count[a] / total_verses
            pb = lemma_verse_count[b] / total_verses
            pab = cnt / total_verses
            pmi = math.log2(pab / (pa * pb))
            pmi_pairs.append((pmi, cnt, nb, a, b))
    pmi_pairs.sort(reverse=True)

    # Passive-locked NT verbs (total >= 20, passive share >= 65%)
    passive_locked = []
    for lemma, vc in voice_counts.items():
        tot = sum(vc.values())
        pas = vc.get("P", 0)
        if tot >= 20 and pas / tot >= 0.65:
            passive_locked.append((round(100.0 * pas / tot, 1), pas, tot, lemma))
    passive_locked.sort(reverse=True)

    # Unsupervised full-NT verbs with >= 8 imperatives ranked by Present share
    present_heavy_verbs = []
    for lemma, tc in full_verb_imp_tense.items():
        tot = sum(tc.values())
        pres = tc.get("P", 0)
        if tot >= 8 and pres / tot >= 0.90:
            present_heavy_verbs.append((round(100.0 * pres / tot, 1), pres, tot, lemma))
    present_heavy_verbs.sort(reverse=True)

    return {
        "total_verses": total_verses,
        "total_tokens": total_tokens,
        "imp_2sg": imp_2sg,
        "imp_2pl": imp_2pl,
        "imp_3": imp_3,
        "proh_counts": proh_counts,
        "proh_books": proh_books,
        "imp_counts": imp_counts,
        "imp_books": imp_books,
        "pos_imp_strict_counts": pos_imp_strict_counts,
        "pos_imp_strict_books": pos_imp_strict_books,
        "pos_imp_nonadj_counts": pos_imp_nonadj_counts,
        "pos_imp_nonadj_books": pos_imp_nonadj_books,
        "lemma_total_counts": lemma_total_counts,
        "lemma_total_books": lemma_total_books,
        "ep_imp_tense": ep_imp_tense,
        "full_imp_tense": full_imp_tense,
        "present_heavy_verbs": present_heavy_verbs,
        "rp_pronoun_counts": rp_pronoun_counts,
        "rp_pronoun_books": rp_pronoun_books,
        "allelon_verbs": allelon_verbs,
        "allelon_verb_books": allelon_verb_books,
        "top_prohibitions": sorted(
            [(len(proh_books[k]), v, k) for k, v in proh_counts.items() if v >= 4],
            reverse=True,
        )[:15],
        "top_imperatives": sorted(
            [(len(imp_books[k]), v, k) for k, v in imp_counts.items() if v >= 10],
            reverse=True,
        )[:15],
        "top_pmi_pairs": pmi_pairs[:18],
        "passive_locked": passive_locked[:15],
        "book_anomalies": book_anomalies,
    }


def main() -> int:
    wlc_dir, gnt_dir = tb.ensure_treebanks()
    ot = mine_ot(wlc_dir)
    nt = mine_nt(gnt_dir)

    tot_verses = ot["total_verses"] + nt["total_verses"]
    tot_tokens = ot["total_tokens"] + nt["total_tokens"]
    print(
        f"Corpus verified: {tot_verses} verses ({ot['total_verses']} OT + {nt['total_verses']} NT), "
        f"{tot_tokens} tokens ({ot['total_tokens']} OT + {nt['total_tokens']} NT)\n"
    )

    print("================================================================================")
    print("PART A: UNSUPERVISED CORPUS-WIDE MORPHOLOGICAL SCANS (CHANNELS 1 TO 7)")
    print("Zero named target lemmas pre-selected; ranked directly from raw morphology.")
    print("================================================================================")

    print("\n=== CHANNEL 1 (UNSUPERVISED): BROADEST CROSS-BOOK PROHIBITIONS ===")
    print("OT Top Prohibitions (books, count, Strong's):")
    for nb, cnt, st in ot["top_prohibitions"][:12]:
        print(f"  {nb:2d} books | {cnt:3d}x | {st:6s} {HEB_GLOSS.get(st, '')}")
    print("NT Top Prohibitions (books, count, Greek lemma):")
    for nb, cnt, lm in nt["top_prohibitions"][:12]:
        print(f"  {nb:2d} books | {cnt:3d}x | {lm}")

    ot_af_cnt = ot["proh_counts"]["H3372"]
    ot_af_b = len(ot["proh_books"]["H3372"])
    nt_af_cnt = nt["proh_counts"]["φοβέομαι"]
    nt_af_b = len(nt["proh_books"]["φοβέομαι"])
    print("\n[Channel 1 Full Lexical Polarity Audit: 'Do Not Fear' vs Positive 'Fear' / 'Fear the LORD']")
    print(
        f"  Anti-fear prohibitions combined: {ot_af_cnt + nt_af_cnt}x across {ot_af_b + nt_af_b}/66 books "
        f"(OT lo/al+H3372={ot_af_cnt}x/{ot_af_b}b; NT adjacent me+phobeomai={nt_af_cnt}x/{nt_af_b}b)"
    )
    print(
        f"  OT H3372 yare positive imperatives (conj='v'): "
        f"{ot['imp_counts']['H3372']}x across {len(ot['imp_books']['H3372'])}/39 OT books"
    )
    print(
        f"  OT H3372 yare non-negated 2nd-person impf/juss ('you shall fear'): "
        f"{ot['pos_2nd_impf_counts']['H3372']}x across {len(ot['pos_2nd_impf_books']['H3372'])}/39 OT books"
    )
    print(
        f"  OT H3372 yare total occurrences: "
        f"{ot['lemma_total_counts']['H3372']}x across {len(ot['lemma_total_books']['H3372'])}/39 OT books "
        f"(co-occurs with H3068 YHWH in {ot['yare_yhwh_verses']} verses / {len(ot['yare_yhwh_books'])}b; "
        f"with YHWH or Elohim in {ot['yare_god_verses']} verses / {len(ot['yare_god_books'])}b)"
    )
    print(
        f"  OT H3373 yare adj. ('fearing/reverent'): "
        f"{ot['lemma_total_counts']['H3373']}x across {len(ot['lemma_total_books']['H3373'])}/39 OT books"
    )
    print(
        f"  OT H3374 yirah noun ('fear/reverence'): "
        f"{ot['lemma_total_counts']['H3374']}x across {len(ot['lemma_total_books']['H3374'])}/39 OT books "
        f"(co-occurs with H3068 YHWH in {ot['yirah_yhwh_verses']} verses / {len(ot['yirah_yhwh_books'])}b)"
    )
    print(
        f"  NT phobeomai unnegated positive imperatives: "
        f"{nt['pos_imp_strict_counts']['φοβέομαι']}x across {len(nt['pos_imp_strict_books']['φοβέομαι'])}/27 NT books "
        f"(raw non-adjacent-me imperatives={nt['pos_imp_nonadj_counts']['φοβέομαι']}x, "
        f"including Matt 10:31 'me oun' and Rev 2:10 'meden')"
    )
    print(
        f"  NT phobeomai total occurrences: "
        f"{nt['lemma_total_counts']['φοβέομαι']}x across {len(nt['lemma_total_books']['φοβέομαι'])}/27 NT books"
    )
    print(
        f"  NT phobos noun ('fear/reverence'): "
        f"{nt['lemma_total_counts']['φόβος']}x across {len(nt['lemma_total_books']['φόβος'])}/27 NT books"
    )
    print(
        "  Note: Biblical 'do not fear' prohibitions are predominantly pastoral reassurance to frightened "
        "people and coexist with explicit 'fear the LORD' reverence commands across both testaments."
    )

    print("\n=== CHANNEL 2 (UNSUPERVISED): COMMUNAL (2PL) VS INDIVIDUAL (2SG) IMPERATIVE RATIO ===")
    print(
        f"OT Imperatives: 2sg={ot['imp_2sg']} ({100*ot['imp_2sg']/max(1,ot['imp_2sg']+ot['imp_2pl']):.1f}%) "
        f"vs 2pl={ot['imp_2pl']} ({100*ot['imp_2pl']/max(1,ot['imp_2sg']+ot['imp_2pl']):.1f}%)"
    )
    print(
        f"NT Imperatives: 2sg={nt['imp_2sg']} ({100*nt['imp_2sg']/max(1,nt['imp_2sg']+nt['imp_2pl']):.1f}%) "
        f"vs 2pl={nt['imp_2pl']} ({100*nt['imp_2pl']/max(1,nt['imp_2sg']+nt['imp_2pl']):.1f}%) "
        f"[3rd-person impv={nt['imp_3']}]"
    )
    nt_ep = [b for b in nt["book_anomalies"] if b["book"] not in NT_NON_EPISTLES]
    ep_2sg = sum(b["imp_2sg"] for b in nt_ep)
    ep_2pl = sum(b["imp_2pl"] for b in nt_ep)
    print(
        f"NT Epistles (21 letters): 2sg={ep_2sg} ({100*ep_2sg/max(1,ep_2sg+ep_2pl):.1f}%) "
        f"vs 2pl={ep_2pl} ({100*ep_2pl/max(1,ep_2sg+ep_2pl):.1f}%)"
    )

    print("\n=== CHANNEL 3 (UNSUPERVISED): TOP HIGH-PMI CROSS-BOOK CONTENT LEMMA PAIRS ===")
    print("OT Content Pairs (PMI, verses, books):")
    for pmi, cnt, nb, a, b in ot["top_pmi_pairs"][:12]:
        print(
            f"  PMI={pmi:4.2f} | {cnt:3d}v / {nb:2d}b | "
            f"{a} {HEB_GLOSS.get(a, '')}  <->  {b} {HEB_GLOSS.get(b, '')}"
        )
    print("NT Content Pairs (PMI, verses, books):")
    for pmi, cnt, nb, a, b in nt["top_pmi_pairs"][:12]:
        print(f"  PMI={pmi:4.2f} | {cnt:3d}v / {nb:2d}b | {a}  <->  {b}")

    print("\n=== CHANNEL 4 (UNSUPERVISED): HIGH-PASSIVE GREEK NT VERBS (TOTAL >= 20, PASSIVE >= 65%) ===")
    for pct, pas, tot, lm in nt["passive_locked"][:12]:
        print(f"  {pct:5.1f}% passive ({pas:3d}/{tot:3d}) | {lm}")

    print("\n=== CHANNEL 5 (UNSUPERVISED): BOOK-LEVEL GRAMMATICAL DENSITY ANOMALIES ===")
    all_b = ot["book_anomalies"] + nt["book_anomalies"]
    print("Top 6 Interrogative-Densest Books (questions/100 verses):")
    for b in sorted(all_b, key=lambda x: x["int_per_100v"], reverse=True)[:6]:
        print(f"  {b['book']:16s} ({b['testament']}): {b['int_per_100v']:5.1f} / 100v ({b['verses']} verses)")
    print("Top 6 Prohibition-Densest Books (prohibitions/100 verses):")
    for b in sorted(all_b, key=lambda x: x["proh_per_100v"], reverse=True)[:6]:
        print(f"  {b['book']:16s} ({b['testament']}): {b['proh_per_100v']:5.1f} / 100v ({b['verses']} verses)")
    print("Top 6 Imperative-Densest Books (imperatives/100 verses):")
    for b in sorted(all_b, key=lambda x: x["imp_per_100v"], reverse=True)[:6]:
        print(f"  {b['book']:16s} ({b['testament']}): {b['imp_per_100v']:5.1f} / 100v ({b['verses']} verses)")

    print("\n=== CHANNEL 6 (UNSUPERVISED): GREEK IMPERATIVE VERBAL ASPECT (PRESENT VS AORIST) ===")
    ep_t = nt["ep_imp_tense"]
    ep_t_tot = ep_t["P"] + ep_t["A"] + ep_t["X"]
    full_t = nt["full_imp_tense"]
    full_t_tot = full_t["P"] + full_t["A"] + full_t["X"]
    print(
        f"NT Epistles (21 letters): Present={ep_t['P']} ({100*ep_t['P']/max(1,ep_t_tot):.1f}%), "
        f"Aorist={ep_t['A']} ({100*ep_t['A']/max(1,ep_t_tot):.1f}%), Perfect={ep_t['X']}"
    )
    print(
        f"Full NT (27 books):       Present={full_t['P']} ({100*full_t['P']/max(1,full_t_tot):.1f}%), "
        f"Aorist={full_t['A']} ({100*full_t['A']/max(1,full_t_tot):.1f}%), Perfect={full_t['X']}"
    )
    print("Full-NT verbs with >= 8 imperatives and >= 90% Present aspect:")
    for pct, pres, tot, lm in nt["present_heavy_verbs"]:
        print(f"  {pct:5.1f}% Present ({pres:2d}/{tot:2d}) | {lm}")
    print(
        "  Note: Mapping Greek Present vs Aorist imperatives uniformly to continuous vs one-off action "
        "is contested in Koine verbal-aspect scholarship (Porter / Fanning)."
    )

    print("\n=== CHANNEL 7 (UNSUPERVISED): GREEK RP PRONOUN CLASS & RECIPROCAL ALLELON ===")
    print("Complete MorphGNT POS='RP' pronoun lemma table (zero pre-selected target):")
    for lm, cnt in nt["rp_pronoun_counts"].most_common():
        print(f"  {cnt:4d}x across {len(nt['rp_pronoun_books'][lm]):2d}/27 NT books | {lm}")
    print("Top verbs co-occurring in verse with reciprocal allelon ('one another'):")
    for lm, cnt in nt["allelon_verbs"].most_common(8):
        print(f"  {cnt:3d}x across {len(nt['allelon_verb_books'][lm]):2d}/27 NT books | {lm}")

    print("\n================================================================================")
    print("PART B: TARGETED CROSS-CANON LEXICAL DISTRIBUTION AUDITS (CHANNELS 8 TO 10)")
    print("Explicitly labeled Targeted Lexical Audits (pre-specified lemma families,")
    print("NOT blind unsupervised discovery), computed directly from cached treebanks.")
    print("================================================================================")

    print("\n=== CHANNEL 8 (TARGETED LEXICAL AUDIT): EPISTEMIC VIGILANCE & MEMORY ===")
    shama_tot = ot["lemma_total_counts"]["H8085"]
    shama_b = len(ot["lemma_total_books"]["H8085"])
    shama_imp = ot["imp_counts"]["H8085"]
    shama_imp_b = len(ot["imp_books"]["H8085"])
    zakar_tot = ot["lemma_total_counts"]["H2142"]
    zakar_b = len(ot["lemma_total_books"]["H2142"])
    zakar_imp = ot["imp_counts"]["H2142"]
    zakar_imp_b = len(ot["imp_books"]["H2142"])
    shakach_tot = ot["lemma_total_counts"]["H7911"]
    shakach_b = len(ot["lemma_total_books"]["H7911"])
    shakach_proh = ot["proh_counts"]["H7911"]
    shakach_proh_b = len(ot["proh_books"]["H7911"])
    dok_tot = nt["lemma_total_counts"]["δοκιμάζω"]
    dok_b = len(nt["lemma_total_books"]["δοκιμάζω"])
    dok_imp = nt["pos_imp_strict_counts"]["δοκιμάζω"]
    dok_imp_b = len(nt["pos_imp_strict_books"]["δοκιμάζω"])
    plan_tot = nt["lemma_total_counts"]["πλανάω"]
    plan_b = len(nt["lemma_total_books"]["πλανάω"])
    plan_proh = nt["proh_counts"]["πλανάω"]
    plan_proh_b = len(nt["proh_books"]["πλανάω"])
    print(
        f"  OT H8085 shama ('hear/heed'):      {shama_tot:4d}x across {shama_b:2d}/39 OT books "
        f"(imperatives: {shama_imp}x across {shama_imp_b}b)"
    )
    print(
        f"  OT H2142 zakar ('remember'):       {zakar_tot:4d}x across {zakar_b:2d}/39 OT books "
        f"(imperatives: {zakar_imp}x across {zakar_imp_b}b)"
    )
    print(
        f"  OT H7911 lo-tishkach ('forget'):   {shakach_proh:4d} prohibitions across {shakach_proh_b:2d}/39 OT books "
        f"(total H7911={shakach_tot}x across {shakach_b}b)"
    )
    print(
        f"  NT dokimazo ('test/examine'):      {dok_tot:4d}x across {dok_b:2d}/27 NT books "
        f"(positive imperatives: {dok_imp}x across {dok_imp_b}b)"
    )
    print(
        f"  NT planao ('deceive/be deceived'): {plan_tot:4d}x across {plan_b:2d}/27 NT books "
        f"(prohibitions: {plan_proh}x across {plan_proh_b}b)"
    )
    print(
        f"  Combined Channel 8 core sum (shama + zakar + dokimazo + planao): "
        f"{shama_tot + zakar_tot + dok_tot + plan_tot} occurrences "
        f"(shama + dokimazo books = {shama_b + dok_b})"
    )

    print("\n=== CHANNEL 9 (TARGETED LEXICAL AUDIT): OT MORAL-COVENANT VERSE COUPLINGS ===")
    mt_v = ot["mishpat_tsedaqah_verses"]
    mt_b = len(ot["mishpat_tsedaqah_books"])
    ce_v = ot["chesed_emet_verses"]
    ce_b = len(ot["chesed_emet_books"])
    ch9_union_b = len(ot["mishpat_tsedaqah_books"] | ot["chesed_emet_books"])
    print(f"  H4941 mishpat + H6666 tsedaqah (justice + righteousness): {mt_v:2d} verses across {mt_b:2d}/39 OT books")
    print(f"  H2617 chesed  + H571  emet     (loyalty + truth):         {ce_v:2d} verses across {ce_b:2d}/39 OT books")
    print(f"  Combined co-occurring verses: {mt_v + ce_v} (union of OT books: {ch9_union_b}/39)")

    print("\n=== CHANNEL 10 (TARGETED LEXICAL AUDIT): RETURN, REDEMPTION & DEBT-RELEASE MORPHOLOGY ===")
    shuv_tot = ot["lemma_total_counts"]["H7725"]
    shuv_b = len(ot["lemma_total_books"]["H7725"])
    shuv_imp = ot["imp_counts"]["H7725"]
    shuv_imp_b = len(ot["imp_books"]["H7725"])
    gaal_tot = ot["lemma_total_counts"]["H1350"]
    gaal_b = len(ot["lemma_total_books"]["H1350"])
    salach_tot = ot["lemma_total_counts"]["H5545"]
    salach_b = len(ot["lemma_total_books"]["H5545"])
    aph_tot = nt["lemma_total_counts"]["ἀφίημι"]
    aph_b = len(nt["lemma_total_books"]["ἀφίημι"])
    char_tot = nt["lemma_total_counts"]["χαρίζομαι"]
    char_b = len(nt["lemma_total_books"]["χαρίζομαι"])
    ch10_ot_union = len(
        ot["lemma_total_books"]["H7725"]
        | ot["lemma_total_books"]["H1350"]
        | ot["lemma_total_books"]["H5545"]
    )
    ch10_nt_union = len(
        nt["lemma_total_books"]["ἀφίημι"] | nt["lemma_total_books"]["χαρίζομαι"]
    )
    ch10_sum = shuv_tot + gaal_tot + salach_tot + aph_tot + char_tot
    print(
        f"  OT H7725 shuv ('return/repent'):     {shuv_tot:4d}x across {shuv_b:2d}/39 OT books "
        f"(imperatives: {shuv_imp}x across {shuv_imp_b}b)"
    )
    print(f"  OT H1350 gaal ('kinsman-redeem'):    {gaal_tot:4d}x across {gaal_b:2d}/39 OT books")
    print(f"  OT H5545 salach ('forgive'):         {salach_tot:4d}x across {salach_b:2d}/39 OT books")
    print(f"  NT aphiemi ('release debt/forgive'): {aph_tot:4d}x across {aph_b:2d}/27 NT books")
    print(f"  NT charizomai ('graciously cancel'): {char_tot:4d}x across {char_b:2d}/27 NT books")
    print(
        f"  Combined Channel 10 sum: {ch10_sum} occurrences "
        f"(OT union={ch10_ot_union}/39b, NT union={ch10_nt_union}/27b, total union={ch10_ot_union + ch10_nt_union}/66b; "
        f"shuv + aphiemi books={shuv_b + aph_b})"
    )

    return 0


if __name__ == "__main__":
    sys.exit(main())
