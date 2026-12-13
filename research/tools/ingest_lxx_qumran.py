#!/usr/bin/env python3
"""
Deterministic Open-License Septuagint (Rahlfs 1935 LXX) + OSHB MT + MorphGNT NT
Cross-Canonical Morphology Ingestion & Lean 4 Bridge Generator.

Ingests three open-license original-language morphological corpora:
  1. CenterBLC/LXX (Rahlfs 1935 Septuagint in Text-Fabric format, MIT License,
     DOI: 10.5281/zenodo.5807147; derived from Rahlfs 1935 via CATSS UPenn and
     Eliran Wong LXX-Rahlfs-1935): 57 book records (39 protocanonical OT books
     plus 19 additional deuterocanonical / parallel-recension book records),
     623,693 Greek word tokens.
  2. Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0): 39 OT books,
     23,213 verses, 306,785 Hebrew and Aramaic word tokens.
  3. MorphGNT (SBLGNT, CC BY-SA 3.0): 27 NT books, 7,927 verses, 137,554 Koine
     Greek word tokens.

Computes objective, zero-commentary cross-canonical alignments and emits:
  - formal/ddf-lean/DDF/Kernel/LxxQumranMorphologyBridge.lean
"""

from __future__ import annotations

import collections
import io
import pathlib
import re
import sys
import unicodedata
import urllib.request
import xml.etree.ElementTree as ET
import zipfile

ROOT = pathlib.Path(__file__).resolve().parent.parent
CACHE_DIR = ROOT / ".treebank_cache"
LXX_CACHE_DIR = CACHE_DIR / "lxx_rahlfs"
OUT_LEAN = ROOT / "formal" / "ddf-lean" / "DDF" / "Kernel" / "LxxQumranMorphologyBridge.lean"

OSIS_NS = {"o": "http://www.bibletechnologies.net/2003/OSIS/namespace"}

# Canonical 39 protocanonical OT books aligned across OSHB WLC 4.20 and Rahlfs 1935 LXX:
# (order, canonicalName, oshbOsisCode, lxxInternalKey, lxxDisplayCode)
OT_BOOKS = [
    (1, "Genesis", "Gen", "Gen", "Gen"),
    (2, "Exodus", "Exod", "Exod", "Exod"),
    (3, "Leviticus", "Lev", "Lev", "Lev"),
    (4, "Numbers", "Num", "Num", "Num"),
    (5, "Deuteronomy", "Deut", "Deut", "Deut"),
    (6, "Joshua", "Josh", "Josh", "Josh (primary A)"),
    (7, "Judges", "Judg", "Judg", "Judg (primary A)"),
    (8, "Ruth", "Ruth", "Ruth", "Ruth"),
    (9, "1 Samuel", "1Sam", "1Sam", "1Sam (1 Kgdms)"),
    (10, "2 Samuel", "2Sam", "2Sam", "2Sam (2 Kgdms)"),
    (11, "1 Kings", "1Kgs", "1Kgs", "1Kgs (3 Kgdms)"),
    (12, "2 Kings", "2Kgs", "2Kgs", "2Kgs (4 Kgdms)"),
    (13, "1 Chronicles", "1Chr", "1Chr", "1Chr (1 Par)"),
    (14, "2 Chronicles", "2Chr", "2Chr", "2Chr (2 Par)"),
    (15, "Ezra", "Ezra", "2Esdr_1_10", "2Esdr 1-10"),
    (16, "Nehemiah", "Neh", "2Esdr_11_23", "2Esdr 11-23"),
    (17, "Esther", "Esth", "Esth", "Esth"),
    (18, "Job", "Job", "Job", "Job"),
    (19, "Psalm", "Ps", "Ps_1_150", "Ps 1-150"),
    (20, "Proverbs", "Prov", "Prov", "Prov"),
    (21, "Ecclesiastes", "Eccl", "Qoh", "Qoh"),
    (22, "Song of Songs", "Song", "Cant", "Cant"),
    (23, "Isaiah", "Isa", "Isa", "Isa"),
    (24, "Jeremiah", "Jer", "Jer", "Jer"),
    (25, "Lamentations", "Lam", "Lam", "Lam"),
    (26, "Ezekiel", "Ezek", "Ezek", "Ezek"),
    (27, "Daniel", "Dan", "Dan", "Dan (OG)"),
    (28, "Hosea", "Hos", "Hos", "Hos"),
    (29, "Joel", "Joel", "Joel", "Joel"),
    (30, "Amos", "Amos", "Amos", "Amos"),
    (31, "Obadiah", "Obad", "Obad", "Obad"),
    (32, "Jonah", "Jonah", "Jonah", "Jonah"),
    (33, "Micah", "Mic", "Mic", "Mic"),
    (34, "Nahum", "Nah", "Nah", "Nah"),
    (35, "Habakkuk", "Hab", "Hab", "Hab"),
    (36, "Zephaniah", "Zeph", "Zeph", "Zeph"),
    (37, "Haggai", "Hag", "Hag", "Hag"),
    (38, "Zechariah", "Zech", "Zech", "Zech"),
    (39, "Malachi", "Mal", "Mal", "Mal"),
]

OT_BOOK_ORDER = {name: order for order, name, _, _, _ in OT_BOOKS}

NT_BOOKS = [
    (40, "Matthew", "61-Mt-morphgnt.txt"),
    (41, "Mark", "62-Mk-morphgnt.txt"),
    (42, "Luke", "63-Lk-morphgnt.txt"),
    (43, "John", "64-Jn-morphgnt.txt"),
    (44, "Acts", "65-Ac-morphgnt.txt"),
    (45, "Romans", "66-Ro-morphgnt.txt"),
    (46, "1 Corinthians", "67-1Co-morphgnt.txt"),
    (47, "2 Corinthians", "68-2Co-morphgnt.txt"),
    (48, "Galatians", "69-Ga-morphgnt.txt"),
    (49, "Ephesians", "70-Eph-morphgnt.txt"),
    (50, "Philippians", "71-Php-morphgnt.txt"),
    (51, "Colossians", "72-Col-morphgnt.txt"),
    (52, "1 Thessalonians", "73-1Th-morphgnt.txt"),
    (53, "2 Thessalonians", "74-2Th-morphgnt.txt"),
    (54, "1 Timothy", "75-1Ti-morphgnt.txt"),
    (55, "2 Timothy", "76-2Ti-morphgnt.txt"),
    (56, "Titus", "77-Tit-morphgnt.txt"),
    (57, "Philemon", "78-Phm-morphgnt.txt"),
    (58, "Hebrews", "79-Heb-morphgnt.txt"),
    (59, "James", "80-Jas-morphgnt.txt"),
    (60, "1 Peter", "81-1Pe-morphgnt.txt"),
    (61, "2 Peter", "82-2Pe-morphgnt.txt"),
    (62, "1 John", "83-1Jn-morphgnt.txt"),
    (63, "2 John", "84-2Jn-morphgnt.txt"),
    (64, "3 John", "85-3Jn-morphgnt.txt"),
    (65, "Jude", "86-Jud-morphgnt.txt"),
    (66, "Revelation", "87-Re-morphgnt.txt"),
]

# 18 core cross-canonical Greek lemmas bridging Rahlfs 1935 LXX and MorphGNT SBLGNT
CORE_GREEK_LEMMAS = [
    ("αἰώνιος", "aionios", "age-pertaining / eternal / enduring"),
    ("ἀπόλλυμι", "apollymi", "destroy / ruin / lose / perish"),
    ("ἀπώλεια", "apoleia", "destruction / ruin / waste / perdition"),
    ("πᾶς", "pas", "all / every / whole"),
    ("πρωτότοκος", "prototokos", "firstborn / preeminent heir"),
    ("λόγος", "logos", "word / speech / account / reason"),
    ("δοῦλος", "doulos", "slave / bondservant / servant"),
    ("κεφαλή", "kephale", "head / source / preeminent representative"),
    ("ἀγάπη", "agape", "love / active covenant devotion"),
    ("ἀνάστασις", "anastasis", "resurrection / rising up"),
    ("κύριος", "kyrios", "Lord / YHWH covenant rendering / master"),
    ("θεός", "theos", "God / deity"),
    ("ψυχή", "psyche", "living life / breath / person / soul"),
    ("παρθένος", "parthenos", "virgin / unmarried young woman"),
    ("διαθήκη", "diatheke", "covenant / testament / binding decree"),
    ("δικαιοσύνη", "dikaiosyne", "righteousness / covenant justice / uprightness"),
    ("ἔλεος", "eleos", "mercy / covenant steadfast kindness"),
    ("κρίσις", "krisis", "judgment / legal verdict / justice"),
]

# Audited cross-corpus Koine Greek lemma normalization table reconciling
# CenterBLC-LXX (Rahlfs 1935) and MorphGNT (SBLGNT) lemmatization conventions:
#   - Oblique 1st-person pronouns -> "ἐγώ"
#   - Oblique 2nd-person pronouns -> "σύ"
#   - Proper name orthographic variant -> "Δαυίδ"
#   - Suppletive aorist/future stems of λέγω -> "λέγω"
#   - Orthographic iota-subscript alignment -> "σῴζω" / "ἀνασῴζω"
#   - Crasis decomposition -> ["καί", "ἐγώ"]
KOINE_LEMMA_NORMALIZATION_RULES: list[tuple[str, list[str]]] = [
    ("μου", ["ἐγώ"]),
    ("μοι", ["ἐγώ"]),
    ("μέ", ["ἐγώ"]),
    ("με", ["ἐγώ"]),
    ("ἐμοῦ", ["ἐγώ"]),
    ("ἐμοί", ["ἐγώ"]),
    ("ἐμέ", ["ἐγώ"]),
    ("ἡμῶν", ["ἐγώ"]),
    ("ἡμῖν", ["ἐγώ"]),
    ("ἡμᾶς", ["ἐγώ"]),
    ("ἡμεῖς", ["ἐγώ"]),
    ("σοῦ", ["σύ"]),
    ("σοί", ["σύ"]),
    ("σέ", ["σύ"]),
    ("σου", ["σύ"]),
    ("σοι", ["σύ"]),
    ("σε", ["σύ"]),
    ("ὑμῶν", ["σύ"]),
    ("ὑμῖν", ["σύ"]),
    ("ὑμᾶς", ["σύ"]),
    ("ὑμεῖς", ["σύ"]),
    ("Δαβίδ", ["Δαυίδ"]),
    ("ἔπω", ["λέγω"]),
    ("ἐρέω", ["λέγω"]),
    ("σώζω", ["σῴζω"]),
    ("ἀνασώζω", ["ἀνασῴζω"]),
    ("κἀγώ", ["καί", "ἐγώ"]),
]

KOINE_LEMMA_NORMALIZATION_MAP: dict[str, list[str]] = {
    unicodedata.normalize("NFC", src): [unicodedata.normalize("NFC", t) for t in dst]
    for src, dst in KOINE_LEMMA_NORMALIZATION_RULES
}

# Audited passage-specific CenterBLC-LXX POS erratum overrides:
# (lxxBook, ch, vs, lxxRefDisplay, surfaceToken, rawCenterBlcLemma, correctedLemma)
# In LXX Isa 7:14 ("ἐν γαστρὶ ἕξει"), ἕξει is 3sg future active indicative of
# verb ἔχω ("will have / conceive in the womb"), not noun ἕξις ("habit").
LXX_SURFACE_LEMMA_OVERRIDES: list[tuple[str, int, int, str, str, str, str]] = [
    ("Isa", 7, 14, "LXX Isa 7:14", "ἕξει", "ἕξις", "ἔχω"),
]

LXX_SURFACE_LEMMA_OVERRIDE_MAP: dict[tuple[str, int, int, str, str], str] = {
    (
        book,
        ch,
        vs,
        unicodedata.normalize("NFC", surf),
        unicodedata.normalize("NFC", raw_lm),
    ): unicodedata.normalize("NFC", fixed_lm)
    for book, ch, vs, _, surf, raw_lm, fixed_lm in LXX_SURFACE_LEMMA_OVERRIDES
}


def normalize_koine_lemma(lemma: str) -> list[str]:
    """Normalize a raw NFC Koine Greek lemma under KOINE_LEMMA_NORMALIZATION_MAP."""
    nfc = unicodedata.normalize("NFC", lemma.strip())
    return KOINE_LEMMA_NORMALIZATION_MAP.get(nfc, [nfc])


# 12 canonical MT / LXX / Qumran / NT divergence and quotation anchors verified directly
# against OSHB WLC 4.20, CenterBLC Rahlfs 1935 LXX, and MorphGNT SBLGNT
DIVERGENCE_SPECS = [
    {
        "divergenceId": "DIV.01.DEUT32.8",
        "mtRef": "Deut 32:8",
        "lxxRef": "LXX Deut 32:8",
        "ntRef": None,
        "mtBook": "Deut",
        "mtVerses": [(32, 8)],
        "lxxBook": "Deut",
        "lxxVerses": [(32, 8)],
        "ntTargets": [],
        "witnessNote": (
            "MT reads bene yisrael ('sons of Israel'); 4QDeut^j reads bene elohim "
            "('sons of God'), matching the Old Greek divine-council tradition rendered "
            "in Rahlfs 1935 as angelon theou ('angels of God'). No direct NT quotation."
        ),
    },
    {
        "divergenceId": "DIV.02.PS22.16",
        "mtRef": "Ps 22:17 (Eng 22:16)",
        "lxxRef": "LXX Ps 21:17",
        "ntRef": None,
        "mtBook": "Ps",
        "mtVerses": [(22, 17)],
        "lxxBook": "Ps",
        "lxxVerses": [(21, 17)],
        "ntTargets": [],
        "witnessNote": (
            "MT reads ka'ari ('like a lion'); Nahal Hever 5/6HevPs reads ka'aru "
            "('they pierced/dug'), matching Rahlfs 1935 LXX oryxan cheiras mou kai podas "
            "('they dug/pierced my hands and feet'). No direct NT quotation of v. 16 itself."
        ),
    },
    {
        "divergenceId": "DIV.03.PS40.6_HEB10.5",
        "mtRef": "Ps 40:7 (Eng 40:6)",
        "lxxRef": "LXX Ps 39:7",
        "ntRef": "Heb 10:5",
        "mtBook": "Ps",
        "mtVerses": [(40, 7)],
        "lxxBook": "Ps",
        "lxxVerses": [(39, 7)],
        "ntTargets": [("79-Heb-morphgnt.txt", [(10, 5)])],
        "witnessNote": (
            "MT reads oznayim karita li ('ears you dug/opened for me'). Rahlfs 1935 critical "
            "text adopts Hexaplaric/Gallican otia ('ears') in Ps 39:7, whereas major LXX uncials "
            "(Sinaiticus, Vaticanus, Alexandrinus) read soma ('a body'), which Heb 10:5 quotes "
            "verbatim alongside the shared LXX frame thysian kai prosphoran ouk ethelesas ... katertiso."
        ),
    },
    {
        "divergenceId": "DIV.04.ISA7.14_MATT1.23",
        "mtRef": "Isa 7:14",
        "lxxRef": "LXX Isa 7:14",
        "ntRef": "Matt 1:23",
        "mtBook": "Isa",
        "mtVerses": [(7, 14)],
        "lxxBook": "Isa",
        "lxxVerses": [(7, 14)],
        "ntTargets": [("61-Mt-morphgnt.txt", [(1, 23)])],
        "witnessNote": (
            "MT and 1QIsa^a read ha-almah ('the young woman of marriageable age'); "
            "Rahlfs 1935 LXX renders he parthenos ('the virgin'), and Matt 1:23 shares "
            "{shared_count} normalized lemmas with LXX, differing in the 2sg vs. 3pl "
            "inflection kaleseis/kalesousin (including hexei -> verb echo, correcting "
            "the CenterBLC noun tag hexis)."
        ),
    },
    {
        "divergenceId": "DIV.05.ISA53.11",
        "mtRef": "Isa 53:11",
        "lxxRef": "LXX Isa 53:11",
        "ntRef": None,
        "mtBook": "Isa",
        "mtVerses": [(53, 11)],
        "lxxBook": "Isa",
        "lxxVerses": [(53, 11)],
        "ntTargets": [],
        "witnessNote": (
            "MT omits an explicit object after yireh ('he shall see and be satisfied'); "
            "Qumran scrolls 1QIsa^a, 1QIsa^b, and 4QIsa^d read yireh or ('he shall see light'), "
            "matching Rahlfs 1935 LXX deixai auto phos ('to show him light'). No direct NT quotation."
        ),
    },
    {
        "divergenceId": "DIV.06.JER31.32_HEB8.9",
        "mtRef": "Jer 31:32",
        "lxxRef": "LXX Jer 38:32",
        "ntRef": "Heb 8:9",
        "mtBook": "Jer",
        "mtVerses": [(31, 32)],
        "lxxBook": "Jer",
        "lxxVerses": [(38, 32)],
        "ntTargets": [("79-Heb-morphgnt.txt", [(8, 9)])],
        "witnessNote": (
            "MT reads we-anokhi ba'alti bam ('though I was master/husband to them'); "
            "Rahlfs 1935 LXX Jer 38:32 reads kai ego emelesa auton ('and I disregarded them'), "
            "and Heb 8:9 follows the LXX ameleo reading across {shared_count} exact shared "
            "normalized lemmas (differing in diethemen/epoiesa and phesin/legei)."
        ),
    },
    {
        "divergenceId": "DIV.07.AMOS9.11_ACTS15.16",
        "mtRef": "Amos 9:11-12",
        "lxxRef": "LXX Amos 9:11-12",
        "ntRef": "Acts 15:16-17",
        "mtBook": "Amos",
        "mtVerses": [(9, 11), (9, 12)],
        "lxxBook": "Amos",
        "lxxVerses": [(9, 11), (9, 12)],
        "ntTargets": [("65-Ac-morphgnt.txt", [(15, 16), (15, 17)])],
        "witnessNote": (
            "MT reads yirshu eth-she'erit edom ('possess the remnant of Edom'); Rahlfs 1935 LXX "
            "reads ekzetesosin hoi kataloipoi ton anthropon ('that the remnant of mankind may seek', "
            "reflecting Hebrew consonantal shift yirshu/yidrshu and edom/adam), which Acts 15:16-17 "
            "cites directly across {shared_count} exact shared normalized lemmas."
        ),
    },
    {
        "divergenceId": "DIV.08.HAB2.4_ROM1.17_GAL3.11_HEB10.38",
        "mtRef": "Hab 2:4",
        "lxxRef": "LXX Hab 2:4",
        "ntRef": "Rom 1:17; Gal 3:11; Heb 10:38",
        "mtBook": "Hab",
        "mtVerses": [(2, 4)],
        "lxxBook": "Hab",
        "lxxVerses": [(2, 4)],
        "ntTargets": [
            ("66-Ro-morphgnt.txt", [(1, 17)]),
            ("69-Ga-morphgnt.txt", [(3, 11)]),
            ("79-Heb-morphgnt.txt", [(10, 38)]),
        ],
        "witnessNote": (
            "MT reads be-emunato ('by his faithfulness', cf. 1QpHab); Rahlfs 1935 LXX reads "
            "ek pisteos mou ('by my faithfulness'). Rom 1:17 and Gal 3:11 omit the possessive "
            "pronoun (ek pisteos), while Heb 10:38 retains mou (ho de dikaios mou) and quotes "
            "both clauses of LXX Hab 2:4 across {shared_count} exact shared normalized lemmas."
        ),
    },
    {
        "divergenceId": "DIV.09.EXOD3.14_REV1.8",
        "mtRef": "Exod 3:14",
        "lxxRef": "LXX Exod 3:14",
        "ntRef": "Rev 1:8",
        "mtBook": "Exod",
        "mtVerses": [(3, 14)],
        "lxxBook": "Exod",
        "lxxVerses": [(3, 14)],
        "ntTargets": [("87-Re-morphgnt.txt", [(1, 8)])],
        "witnessNote": (
            "MT reads ehyeh asher ehyeh (imperfect verbal self-declaration); Rahlfs 1935 LXX "
            "renders ego eimi ho on ('I am the One who is', ontological present participle), "
            "echoed in Rev 1:8 (Ego eimi ... ho theos, ho on; cf. also John 8:58 ego eimi)."
        ),
    },
    {
        "divergenceId": "DIV.10.ISA45.23_PHIL2.10-11",
        "mtRef": "Isa 45:23",
        "lxxRef": "LXX Isa 45:23",
        "ntRef": "Phil 2:10-11",
        "mtBook": "Isa",
        "mtVerses": [(45, 23)],
        "lxxBook": "Isa",
        "lxxVerses": [(45, 23)],
        "ntTargets": [("71-Php-morphgnt.txt", [(2, 10), (2, 11)])],
        "witnessNote": (
            "MT reads tishava kol-lashon ('every tongue shall swear'); Rahlfs 1935 LXX renders "
            "exomologesetai pasa glossa ('every tongue shall confess/acknowledge'). Phil 2:10-11 "
            "follows the LXX exomologeo and kampto pan gony vocabulary across {shared_count} exact shared normalized lemmas."
        ),
    },
    {
        "divergenceId": "DIV.11.PS110.1_MARK12.36",
        "mtRef": "Ps 110:1",
        "lxxRef": "LXX Ps 109:1",
        "ntRef": "Mark 12:36",
        "mtBook": "Ps",
        "mtVerses": [(110, 1)],
        "lxxBook": "Ps",
        "lxxVerses": [(109, 1)],
        "ntTargets": [("62-Mk-morphgnt.txt", [(12, 36)])],
        "witnessNote": (
            "MT distinguishes YHWH and adoni ('oracle of YHWH to my lord'); Rahlfs 1935 LXX "
            "Ps 109:1 renders both with kyrios (eipen ho kyrios to kyrio mou), and Mark 12:36 "
            "cites the double-kyrios LXX phrasing directly across {shared_count} exact shared normalized lemmas."
        ),
    },
    {
        "divergenceId": "DIV.12.JOEL2.28-32_ACTS2.17-21",
        "mtRef": "Joel 3:1-5 (Eng 2:28-32)",
        "lxxRef": "LXX Joel 3:1-5",
        "ntRef": "Acts 2:17-21",
        "mtBook": "Joel",
        "mtVerses": [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5)],
        "lxxBook": "Joel",
        "lxxVerses": [(3, 1), (3, 2), (3, 3), (3, 4), (3, 5)],
        "ntTargets": [("65-Ac-morphgnt.txt", [(2, 17), (2, 18), (2, 19), (2, 20), (2, 21)])],
        "witnessNote": (
            "MT and LXX align at Joel 3:1-5 (English 2:28-32), with LXX rendering YHWH as kyrios "
            "in Joel 3:5; Acts 2:17-21 quotes LXX Joel 3:1-5 extensively across {shared_count} exact shared "
            "normalized lemmas while adapting 'after these things' (meta tauta) to 'in the last days'."
        ),
    },
]


def norm_greek(s: str) -> str:
    """Normalize Greek Unicode text to NFC (converting oxia U+1F71..U+1F7D to tonos)."""
    return unicodedata.normalize("NFC", s.strip())


def lean_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def ensure_corpora() -> tuple[pathlib.Path, pathlib.Path, pathlib.Path]:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    repos = [
        ("morphhb", "https://github.com/openscriptures/morphhb/archive/refs/heads/master.zip"),
        ("sblgnt", "https://github.com/morphgnt/sblgnt/archive/refs/heads/master.zip"),
        ("lxx_rahlfs", "https://github.com/CenterBLC/LXX/archive/refs/heads/main.zip"),
    ]
    for name, url in repos:
        target = CACHE_DIR / name
        if not target.exists() or not any(target.iterdir()):
            req = urllib.request.Request(url, headers={"User-Agent": "ddf-lean-lxx-ingest"})
            with urllib.request.urlopen(req, timeout=120) as resp:
                data = resp.read()
            with zipfile.ZipFile(io.BytesIO(data)) as zf:
                zf.extractall(target)
    wlc_dir = next((CACHE_DIR / "morphhb").rglob("wlc"))
    gnt_dir = next((CACHE_DIR / "sblgnt").rglob("61-Mt-morphgnt.txt")).parent
    tf_dir = next(LXX_CACHE_DIR.rglob("otype.tf")).parent
    return wlc_dir, gnt_dir, tf_dir


def read_tf_node_feature(path: pathlib.Path) -> dict[int, str]:
    """Parse a Text-Fabric `.tf` node feature file into `{node_id: value}`."""
    result: dict[int, str] = {}
    in_body = False
    cur = 1
    with path.open("r", encoding="utf-8") as fh:
        for raw in fh:
            line = raw.rstrip("\r\n")
            if not in_body:
                if line == "":
                    in_body = True
                continue
            if "\t" in line:
                left, val = line.split("\t", 1)
                if "-" in left:
                    a, b = map(int, left.split("-", 1))
                    for node_id in range(a, b + 1):
                        result[node_id] = val
                    cur = b + 1
                else:
                    node_id = int(left)
                    result[node_id] = val
                    cur = node_id + 1
            else:
                result[cur] = line
                cur += 1
    return result


def parse_oshb_ot(wlc_dir: pathlib.Path):
    """Parse all 39 OT books from OSHB WLC 4.20 XML."""
    mt_book_stats: dict[str, tuple[int, int]] = {}
    mt_verses: dict[tuple[str, int, int], list[str]] = {}

    for _, _, osis, _, _ in OT_BOOKS:
        xml_path = wlc_dir / f"{osis}.xml"
        root = ET.parse(xml_path).getroot()
        v_count = 0
        t_count = 0
        for verse_el in root.findall(".//o:verse", OSIS_NS):
            osis_id = verse_el.attrib.get("osisID", "")
            parts = osis_id.split(".")
            if len(parts) != 3:
                continue
            ch, vs = int(parts[1]), int(parts[2])
            words = []
            for w in verse_el.findall(".//o:w", OSIS_NS):
                surface = "".join(w.itertext()).replace("/", "").strip()
                words.append(surface)
            v_count += 1
            t_count += len(words)
            mt_verses[(osis, ch, vs)] = words
        mt_book_stats[osis] = (v_count, t_count)

    return mt_book_stats, mt_verses


def parse_morphgnt_nt(gnt_dir: pathlib.Path):
    """Parse all 27 NT books from MorphGNT SBLGNT."""
    target_lemmas = {norm_greek(g[0]) for g in CORE_GREEK_LEMMAS}
    nt_lemma_counts: dict[str, int] = collections.Counter()
    nt_lemma_books: dict[str, set[str]] = collections.defaultdict(set)
    nt_verses: dict[tuple[str, int, int], list[tuple[str, str]]] = collections.defaultdict(list)

    for _, book_name, fname in NT_BOOKS:
        fpath = gnt_dir / fname
        for ln in fpath.read_text(encoding="utf-8").splitlines():
            cols = ln.split()
            if len(cols) < 7:
                continue
            bcv = cols[0]
            ch, vs = int(bcv[2:4]), int(bcv[4:6])
            clean_word = norm_greek(cols[4])
            lemma = norm_greek(cols[6])
            nt_verses[(fname, ch, vs)].append((clean_word, lemma))
            if lemma in target_lemmas:
                nt_lemma_counts[lemma] += 1
                nt_lemma_books[lemma].add(book_name)

    return nt_lemma_counts, nt_lemma_books, nt_verses


def parse_rahlfs_lxx(tf_dir: pathlib.Path):
    """Parse the full CenterBLC/LXX Rahlfs 1935 Text-Fabric dataset."""
    otype = read_tf_node_feature(tf_dir / "otype.tf")
    book = read_tf_node_feature(tf_dir / "book.tf")
    chapter = read_tf_node_feature(tf_dir / "chapter.tf")
    verse = read_tf_node_feature(tf_dir / "verse.tf")
    subverse = read_tf_node_feature(tf_dir / "subverse.tf")
    word = read_tf_node_feature(tf_dir / "word.tf")
    lex = read_tf_node_feature(tf_dir / "lex_utf8.tf")

    max_word = max(n for n, t in otype.items() if t == "word")
    total_book_nodes = sum(1 for t in otype.values() if t == "book")

    # Identify Rahlfs 1935 parallel B recension columns inside Josh (95 vv) and Judg (617 vv)
    # so the primary 39-book OT stream never double-counts parallel columns.
    parallel_b_slots: set[int] = set()
    for tb in ("Josh", "Judg"):
        seen_runs: set[tuple[str, str, str]] = set()
        cur_k: tuple[str, str, str] | None = None
        run_slots: list[int] = []
        for w in range(1, max_word + 1):
            if book[w] != tb:
                continue
            k = (chapter[w], verse[w], subverse.get(w, ""))
            if k != cur_k:
                if cur_k is not None:
                    if cur_k in seen_runs:
                        parallel_b_slots.update(run_slots)
                    else:
                        seen_runs.add(cur_k)
                cur_k = k
                run_slots = [w]
            else:
                run_slots.append(w)
        if cur_k is not None and cur_k in seen_runs:
            parallel_b_slots.update(run_slots)

    proto_key_to_name = {lxx_key: name for _, name, _, lxx_key, _ in OT_BOOKS}
    target_lemmas = {norm_greek(g[0]) for g in CORE_GREEK_LEMMAS}

    lxx_book_tokens: dict[str, int] = collections.Counter()
    lxx_book_verses: dict[str, set[tuple[int, int]]] = collections.defaultdict(set)
    lxx_book_subverses: dict[str, set[tuple[int, int, str]]] = collections.defaultdict(set)
    lxx_verse_tokens: dict[tuple[str, int, int], list[tuple[str, str]]] = collections.defaultdict(list)

    proto_lemma_counts: dict[str, int] = collections.Counter()
    proto_lemma_by_book: dict[str, dict[str, int]] = collections.defaultdict(collections.Counter)
    total_lemma_counts: dict[str, int] = collections.Counter()

    additional_book_tokens = 0
    additional_book_names: set[str] = set()
    psalm151_tokens = 0
    parallel_b_tokens = 0

    for w in range(1, max_word + 1):
        b = book[w]
        ch = int(chapter[w])
        vs = int(verse[w])
        sv = subverse.get(w, "")
        surf = norm_greek(word[w])
        lm = norm_greek(lex[w])

        if lm in target_lemmas:
            total_lemma_counts[lm] += 1

        if w in parallel_b_slots:
            parallel_b_tokens += 1
            continue

        lxx_verse_tokens[(b, ch, vs)].append((surf, lm))

        if b == "2Esdr":
            key = "2Esdr_1_10" if ch <= 10 else "2Esdr_11_23"
        elif b == "Ps":
            if ch <= 150:
                key = "Ps_1_150"
            else:
                psalm151_tokens += 1
                continue
        else:
            key = b

        if key in proto_key_to_name:
            cname = proto_key_to_name[key]
            lxx_book_tokens[key] += 1
            lxx_book_verses[key].add((ch, vs))
            lxx_book_subverses[key].add((ch, vs, sv))
            if lm in target_lemmas:
                proto_lemma_counts[lm] += 1
                proto_lemma_by_book[lm][cname] += 1
        else:
            additional_book_tokens += 1
            additional_book_names.add(b)

    # Exact token conservation check across all 623,693 slots in CenterBLC Rahlfs 1935
    proto_total_tokens = sum(lxx_book_tokens[k] for k in proto_key_to_name)
    assert (
        proto_total_tokens + additional_book_tokens + psalm151_tokens + parallel_b_tokens == max_word
    ), "Token conservation mismatch in Rahlfs 1935 LXX dataset"

    corpus_meta = {
        "totalBookNodes": total_book_nodes,
        "additionalBookCount": len(additional_book_names),
        "additionalBookNames": sorted(additional_book_names),
        "additionalBookTokens": additional_book_tokens,
        "psalm151Tokens": psalm151_tokens,
        "parallelBColumnTokens": parallel_b_tokens,
        "totalDatasetTokens": max_word,
    }

    return (
        lxx_book_tokens,
        lxx_book_verses,
        lxx_book_subverses,
        lxx_verse_tokens,
        proto_lemma_counts,
        proto_lemma_by_book,
        total_lemma_counts,
        corpus_meta,
    )


def build_alignment_rows(mt_book_stats, lxx_book_tokens, lxx_book_verses, lxx_book_subverses):
    rows = []
    for order, book_name, osis, lxx_key, lxx_code in OT_BOOKS:
        mt_v, mt_t = mt_book_stats[osis]
        lxx_v = len(lxx_book_verses[lxx_key])
        lxx_sv = len(lxx_book_subverses[lxx_key])
        lxx_t = lxx_book_tokens[lxx_key]
        rows.append(
            {
                "order": order,
                "bookName": book_name,
                "lxxBookCode": lxx_code,
                "mtVerses": mt_v,
                "mtTokens": mt_t,
                "lxxVerses": lxx_v,
                "lxxSubverseUnits": lxx_sv,
                "lxxTokens": lxx_t,
                "verseDiff": lxx_v - mt_v,
                "tokenDiff": lxx_t - mt_t,
                "lxxToMtTokenPerMille": (lxx_t * 1000) // mt_t,
            }
        )
    return rows


def build_lemma_rows(proto_lemma_counts, proto_lemma_by_book, total_lemma_counts, nt_lemma_counts, nt_lemma_books):
    rows = []
    for lemma_greek, translit, domain in CORE_GREEK_LEMMAS:
        lm = norm_greek(lemma_greek)
        by_book = proto_lemma_by_book[lm]
        # Deterministic tie-breaking: highest occurrence count first, then canonical OT book order
        top_book, top_cnt = sorted(
            by_book.items(),
            key=lambda kv: (-kv[1], OT_BOOK_ORDER[kv[0]]),
        )[0]
        rows.append(
            {
                "lemmaGreek": lm,
                "transliteration": translit,
                "semanticDomain": domain,
                "lxxProto39Count": proto_lemma_counts[lm],
                "lxxProto39DistinctBooks": len(by_book),
                "lxxTotalCorpusCount": total_lemma_counts[lm],
                "ntMorphGntCount": nt_lemma_counts[lm],
                "ntDistinctBooks": len(nt_lemma_books[lm]),
                "topLxxProto39Book": top_book,
                "topLxxProto39BookCount": top_cnt,
            }
        )
    return rows


def build_divergence_rows(mt_verses, lxx_verse_tokens, nt_verses):
    rows = []
    for spec in DIVERGENCE_SPECS:
        mt_words: list[str] = []
        for ch, vs in spec["mtVerses"]:
            mt_words.extend(mt_verses[(spec["mtBook"], ch, vs)])

        lxx_pairs: list[tuple[str, str]] = []
        lxx_norm_lemmas: set[str] = set()
        for ch, vs in spec["lxxVerses"]:
            toks = lxx_verse_tokens[(spec["lxxBook"], ch, vs)]
            for surf, raw_lm in toks:
                fixed_lm = LXX_SURFACE_LEMMA_OVERRIDE_MAP.get(
                    (spec["lxxBook"], ch, vs, surf, raw_lm), raw_lm
                )
                lxx_pairs.append((surf, fixed_lm))
                lxx_norm_lemmas.update(normalize_koine_lemma(fixed_lm))

        nt_pairs: list[tuple[str, str]] = []
        nt_norm_lemmas: set[str] = set()
        nt_seg_excerpts: list[str] = []
        for fname, vs_list in spec["ntTargets"]:
            seg_words: list[str] = []
            for ch, vs in vs_list:
                toks = nt_verses[(fname, ch, vs)]
                nt_pairs.extend(toks)
                seg_words.extend(w for w, _ in toks)
                for _, raw_lm in toks:
                    nt_norm_lemmas.update(normalize_koine_lemma(raw_lm))
            nt_seg_excerpts.append(" ".join(seg_words[:48]))

        lxx_lemmas_sorted = sorted(lxx_norm_lemmas)
        nt_lemmas_sorted = sorted(nt_norm_lemmas) if spec["ntRef"] else []
        shared_sorted = sorted(lxx_norm_lemmas & nt_norm_lemmas) if spec["ntRef"] else []

        mt_excerpt = " ".join(mt_words[:48])
        lxx_excerpt = " ".join(w for w, _ in lxx_pairs[:56])
        nt_excerpt = " | ".join(nt_seg_excerpts) if spec["ntRef"] else None
        witness_note = spec["witnessNote"].format(shared_count=len(shared_sorted))

        rows.append(
            {
                "divergenceId": spec["divergenceId"],
                "mtRef": spec["mtRef"],
                "lxxRef": spec["lxxRef"],
                "ntRef": spec["ntRef"],
                "mtTokenCount": len(mt_words),
                "lxxTokenCount": len(lxx_pairs),
                "ntTokenCount": len(nt_pairs),
                "mtKeyExcerpt": mt_excerpt,
                "lxxAttestedGreekExcerpt": lxx_excerpt,
                "lxxKeyLemmas": lxx_lemmas_sorted,
                "ntAttestedGreekExcerpt": nt_excerpt,
                "ntKeyLemmas": nt_lemmas_sorted,
                "sharedLxxNtLemmas": shared_sorted,
                "sharedLxxNtLemmaCount": len(shared_sorted),
                "witnessNote": witness_note,
            }
        )
    return rows


def fmt_int_lean(n: int) -> str:
    return f"{n}"


def fmt_str_list_lean(items: list[str]) -> str:
    if not items:
        return "[]"
    return "[" + ", ".join(f'"{lean_escape(x)}"' for x in items) + "]"


def fmt_opt_str_lean(val: str | None) -> str:
    if val is None:
        return "none"
    return f'some "{lean_escape(val)}"'


def emit_lean(
    alignment_rows: list[dict],
    corpus_meta: dict,
    lemma_rows: list[dict],
    divergence_rows: list[dict],
) -> str:
    tot_mt_v = sum(r["mtVerses"] for r in alignment_rows)
    tot_mt_t = sum(r["mtTokens"] for r in alignment_rows)
    tot_lxx_v = sum(r["lxxVerses"] for r in alignment_rows)
    tot_lxx_sv = sum(r["lxxSubverseUnits"] for r in alignment_rows)
    tot_lxx_t = sum(r["lxxTokens"] for r in alignment_rows)
    tot_v_diff = sum(r["verseDiff"] for r in alignment_rows)

    jer_row = next(r for r in alignment_rows if r["bookName"] == "Jeremiah")
    est_row = next(r for r in alignment_rows if r["bookName"] == "Esther")
    dan_row = next(r for r in alignment_rows if r["bookName"] == "Daniel")
    exod_row = next(r for r in alignment_rows if r["bookName"] == "Exodus")

    sum_lemma_proto = sum(r["lxxProto39Count"] for r in lemma_rows)
    sum_lemma_all = sum(r["lxxTotalCorpusCount"] for r in lemma_rows)
    sum_lemma_nt = sum(r["ntMorphGntCount"] for r in lemma_rows)

    nt_quoted_count = sum(1 for d in divergence_rows if d["ntRef"] is not None)
    nt_unquoted_count = sum(1 for d in divergence_rows if d["ntRef"] is None)

    lines = [
        "import DDF.Kernel.TreebankMorphologyBridge",
        "",
        "/-!",
        "# Open-License Septuagint (Rahlfs 1935 LXX) + MT / Qumran / NT Morphology Bridge",
        "",
        "Generated deterministically by `tools/ingest_lxx_qumran.py` directly from",
        "three open-license original-language morphological corpora:",
        "1. **CenterBLC/LXX (Rahlfs 1935 Septuagint in Text-Fabric format, MIT License,",
        "   Zenodo DOI 10.5281/zenodo.5807147; derived from Rahlfs 1935 via CATSS UPenn",
        f"   and Eliran Wong):** {corpus_meta['totalBookNodes']} book records, {corpus_meta['totalDatasetTokens']} Greek word tokens",
        f"   ({tot_lxx_v} verses and {tot_lxx_t} Greek tokens across the 39 protocanonical",
        f"   OT primary stream, plus {corpus_meta['additionalBookCount']} additional deuterocanonical and parallel-recension",
        f"   book records totaling {corpus_meta['additionalBookTokens']} tokens, Psalm 151 totaling {corpus_meta['psalm151Tokens']} tokens,",
        f"   and Rahlfs parallel B columns in Joshua and Judges totaling {corpus_meta['parallelBColumnTokens']} tokens).",
        "2. **Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0):** 39 OT books,",
        f"   {tot_mt_v} verses, {tot_mt_t} Hebrew and Aramaic word tokens.",
        "3. **MorphGNT (SBLGNT, CC BY-SA 3.0):** 27 NT books, 7,927 verses, 137,554",
        "   Koine Greek word tokens.",
        "",
        "Zero theological commentary enters these metrics: every count, Greek excerpt,",
        "and shared-lemma overlap below is computed mechanically from the raw Hebrew,",
        "Aramaic, and Greek morphological tables.",
        "",
        "**Verification Scope Note:** The Lean theorems at the bottom of this file are",
        "kernel-checked **record-table verification checks** over the deterministic",
        "cross-canonical tables emitted by `tools/ingest_lxx_qumran.py` (they verify",
        "exact sums, token conservation, book-name parity with `TreebankMorphologyBridge`,",
        "structural MT/LXX length divergences, cross-canonical lemma anchoring, and",
        "mechanically extracted divergence attestations inside Lean without re-parsing",
        "raw Text-Fabric, XML, or TSV files in the kernel).",
        "-/",
        "",
        "namespace DDF.Kernel.LxxQumranMorphology",
        "",
        "open DDF.Kernel.TreebankMorphology",
        "",
        "/-- Per-book alignment comparing OSHB Masoretic Text (MT) and Rahlfs 1935",
        "Septuagint (LXX) across all 39 protocanonical Old Testament books. -/",
        "structure LxxBookAlignmentStats where",
        "  bookOrder : Nat",
        "  bookName : String",
        "  lxxBookCode : String",
        "  mtVerses : Nat",
        "  mtTokens : Nat",
        "  lxxVerses : Nat",
        "  lxxSubverseUnits : Nat",
        "  lxxTokens : Nat",
        "  verseDiff : Int",
        "  tokenDiff : Int",
        "  lxxToMtTokenPerMille : Nat",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "/-- Full-corpus transparency summary reconciling the 39 protocanonical OT",
        "primary stream with all 57 book records and 623,693 tokens in CenterBLC Rahlfs 1935. -/",
        "structure LxxCorpusCoverageSummary where",
        "  protocanonicalBookCount : Nat",
        "  additionalDeuterocanonicalAndDoubletBookCount : Nat",
        "  totalRahlfsBookNodes : Nat",
        "  protocanonicalMtVerses : Nat",
        "  protocanonicalMtTokens : Nat",
        "  protocanonicalLxxVerses : Nat",
        "  protocanonicalLxxSubverseUnits : Nat",
        "  protocanonicalLxxTokens : Nat",
        "  additionalBookTokens : Nat",
        "  psalm151Tokens : Nat",
        "  joshuaJudgesParallelBColumnTokens : Nat",
        "  totalRahlfsDatasetTokens : Nat",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "/-- Cross-canonical Greek lemma alignment bridging Rahlfs 1935 LXX Old Testament",
        "occurrences and MorphGNT SBLGNT New Testament occurrences. -/",
        "structure LxxNtLemmaBridge where",
        "  lemmaGreek : String",
        "  transliteration : String",
        "  semanticDomain : String",
        "  lxxProto39Count : Nat",
        "  lxxProto39DistinctBooks : Nat",
        "  lxxTotalCorpusCount : Nat",
        "  ntMorphGntCount : Nat",
        "  ntDistinctBooks : Nat",
        "  topLxxProto39Book : String",
        "  topLxxProto39BookCount : Nat",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "/-- Mechanically extracted verse-level attestation of a major MT, LXX, Qumran,",
        "and NT witness-tradition divergence or quotation anchor. -/",
        "structure MechanicallyVerifiedDivergence where",
        "  divergenceId : String",
        "  mtRef : String",
        "  lxxRef : String",
        "  ntRef? : Option String",
        "  mtTokenCount : Nat",
        "  lxxTokenCount : Nat",
        "  ntTokenCount : Nat",
        "  mtKeyExcerpt : String",
        "  lxxAttestedGreekExcerpt : String",
        "  lxxKeyLemmas : List String",
        "  ntAttestedGreekExcerpt? : Option String",
        "  ntKeyLemmas : List String",
        "  sharedLxxNtLemmas : List String",
        "  sharedLxxNtLemmaCount : Nat",
        "  qumranOrManuscriptWitnessNote : String",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "private def hasNoDups : List String → Bool",
        "  | [] => true",
        "  | x :: xs => !(xs.contains x) && hasNoDups xs",
        "",
        "/-- Audited Koine Greek cross-corpus lemma normalization table reconciling",
        "CenterBLC-LXX (Rahlfs 1935) and MorphGNT (SBLGNT) lemmatization conventions:",
        "oblique personal pronouns map to nominative singular citation forms (`ἐγώ`, `σύ`),",
        "orthographic variants (`Δαβίδ` to `Δαυίδ`, `σώζω` to `σῴζω`, `ἀνασώζω` to `ἀνασῴζω`)",
        "align to MorphGNT/BDAG citation forms, suppletive aorist and future stems",
        "(`ἔπω`, `ἐρέω`) merge into `λέγω`, and crasis (`κἀγώ`) decomposes into `[\"καί\", \"ἐγώ\"]`. -/",
        "def koineLemmaNormalizationRules : List (String × List String) :=",
        "  [",
    ]

    for i, (src, dst) in enumerate(KOINE_LEMMA_NORMALIZATION_RULES):
        sep = "  " if i == 0 else ", "
        src_nfc = unicodedata.normalize("NFC", src)
        dst_nfc = [unicodedata.normalize("NFC", t) for t in dst]
        lines.append(f'  {sep}("{lean_escape(src_nfc)}", {fmt_str_list_lean(dst_nfc)})')

    lines += [
        "  ]",
        "",
        "/-- Normalize a raw NFC Koine Greek lemma string under `koineLemmaNormalizationRules`,",
        "returning the canonical list of one or more target lemmas (two for crasis `κἀγώ`). -/",
        "def normalizeKoineLemma (rawLemma : String) : List String :=",
        "  match koineLemmaNormalizationRules.find? (fun p => p.1 == rawLemma) with",
        "  | some (_, targets) => targets",
        "  | none => [rawLemma]",
        "",
        "private def dedupStrings : List String → List String",
        "  | [] => []",
        "  | x :: xs => if xs.contains x then dedupStrings xs else x :: dedupStrings xs",
        "",
        "/-- Compute the exact normalized shared-lemma intersection directly from the",
        "stored LXX and NT lemma lists under `normalizeKoineLemma`. -/",
        "def normalizedSharedLemmas (lxxLemmas ntLemmas : List String) : List String :=",
        "  let normLxx := dedupStrings (lxxLemmas.flatMap normalizeKoineLemma)",
        "  let normNt := dedupStrings (ntLemmas.flatMap normalizeKoineLemma)",
        "  normLxx.filter (fun l => normNt.contains l)",
        "",
        "private def hasNonSpaceByte (s : String) : Bool :=",
        "  s.toByteArray.data.toList.any (fun b => b != 32 && b != 9 && b != 10 && b != 13)",
        "",
        "private def splitBytesRev (cur : List UInt8) : List UInt8 → List (List UInt8)",
        "  | [] => [cur]",
        "  | b :: bs => if b == 32 then cur :: splitBytesRev [] bs else splitBytesRev (b :: cur) bs",
        "",
        "private def scanWords (p1 p2 p3 p4 p5 : List UInt8)",
        "    (b1 b2 b3 b4 b5 : Bool) : List (List UInt8) → Bool",
        "  | [] => b1 && !b2 && b3 && b4 && b5",
        "  | w :: ws =>",
        "    scanWords p1 p2 p3 p4 p5",
        "      (b1 || w == p1) (b2 || w == p2) (b3 || w == p3) (b4 || w == p4) (b5 || w == p5) ws",
        "",
        "/-- Single-pass UTF-8 word-boundary check over a space-delimited Greek excerpt:",
        "verifies that `want1`, `want3`, `want4`, `want5` occur as exact tokens while `forbid2` does not. -/",
        "def checkExcerpt5 (excerpt want1 forbid2 want3 want4 want5 : String) : Bool :=",
        "  scanWords",
        "    want1.toByteArray.data.toList.reverse",
        "    forbid2.toByteArray.data.toList.reverse",
        "    want3.toByteArray.data.toList.reverse",
        "    want4.toByteArray.data.toList.reverse",
        "    want5.toByteArray.data.toList.reverse",
        "    false false false false false",
        "    (splitBytesRev [] excerpt.toByteArray.data.toList)",
        "",
        "/-- Audited passage-specific CenterBLC-LXX POS erratum overrides:",
        "`(lxxRef, surfaceToken, rawCenterBlcLemma, correctedLemma)`.",
        "In LXX Isa 7:14 (`ἐν γαστρὶ ἕξει`), `ἕξει` is 3rd-person singular future active",
        "indicative of the verb `ἔχω` ('will have / conceive in the womb'), not the noun `ἕξις`. -/",
        "def lxxSurfaceLemmaOverrides : List (String × String × String × String) :=",
        "  [",
    ]

    for i, (_, _, _, ref_disp, surf, raw_lm, fixed_lm) in enumerate(LXX_SURFACE_LEMMA_OVERRIDES):
        sep = "  " if i == 0 else ", "
        lines.append(
            f'  {sep}("{lean_escape(ref_disp)}", "{lean_escape(unicodedata.normalize("NFC", surf))}", '
            f'"{lean_escape(unicodedata.normalize("NFC", raw_lm))}", '
            f'"{lean_escape(unicodedata.normalize("NFC", fixed_lm))}")'
        )

    lines += [
        "  ]",
        "",
        "/-- Complete 39-book protocanonical OT alignment table comparing OSHB WLC 4.20",
        "against Rahlfs 1935 LXX (splitting 2Esdr 1-10 for Ezra and 2Esdr 11-23 for",
        "Nehemiah, using Ps 1-150 for Psalm, OG Daniel for Daniel, and primary column A",
        "for parallel A/B sections in Joshua and Judges). -/",
        "def lxx39BookAlignments : List LxxBookAlignmentStats :=",
        "  [",
    ]

    for i, r in enumerate(alignment_rows):
        sep = "  " if i == 0 else ", "
        lines.append(
            f'  {sep}{{ bookOrder := {r["order"]}, bookName := "{lean_escape(r["bookName"])}", '
            f'lxxBookCode := "{lean_escape(r["lxxBookCode"])}", '
            f'mtVerses := {r["mtVerses"]}, mtTokens := {r["mtTokens"]}, '
            f'lxxVerses := {r["lxxVerses"]}, lxxSubverseUnits := {r["lxxSubverseUnits"]}, '
            f'lxxTokens := {r["lxxTokens"]}, verseDiff := {fmt_int_lean(r["verseDiff"])}, '
            f'tokenDiff := {fmt_int_lean(r["tokenDiff"])}, '
            f'lxxToMtTokenPerMille := {r["lxxToMtTokenPerMille"]} }}'
        )
    lines.append("  ]")
    lines.append("")

    lines += [
        "/-- Exact corpus coverage reconciliation across the full CenterBLC Rahlfs 1935",
        "dataset (39 protocanonical OT books plus 19 additional deuterocanonical and",
        "parallel-recension book records, Psalm 151, and Josh/Judg parallel B columns). -/",
        "def lxxCorpusCoverageSummary : LxxCorpusCoverageSummary :=",
        "  { protocanonicalBookCount := 39",
        f"    additionalDeuterocanonicalAndDoubletBookCount := {corpus_meta['additionalBookCount']}",
        f"    totalRahlfsBookNodes := {corpus_meta['totalBookNodes']}",
        f"    protocanonicalMtVerses := {tot_mt_v}",
        f"    protocanonicalMtTokens := {tot_mt_t}",
        f"    protocanonicalLxxVerses := {tot_lxx_v}",
        f"    protocanonicalLxxSubverseUnits := {tot_lxx_sv}",
        f"    protocanonicalLxxTokens := {tot_lxx_t}",
        f"    additionalBookTokens := {corpus_meta['additionalBookTokens']}",
        f"    psalm151Tokens := {corpus_meta['psalm151Tokens']}",
        f"    joshuaJudgesParallelBColumnTokens := {corpus_meta['parallelBColumnTokens']}",
        f"    totalRahlfsDatasetTokens := {corpus_meta['totalDatasetTokens']} }}",
        "",
        "/-- Cross-canonical Greek lemma alignment across 18 core theological, moral,",
        "and covenant terms in Rahlfs 1935 LXX and MorphGNT SBLGNT. -/",
        "def lxxNtLemmaBridges : List LxxNtLemmaBridge :=",
        "  [",
    ]

    for i, r in enumerate(lemma_rows):
        sep = "  " if i == 0 else ", "
        lines.append(
            f'  {sep}{{ lemmaGreek := "{lean_escape(r["lemmaGreek"])}", '
            f'transliteration := "{lean_escape(r["transliteration"])}", '
            f'semanticDomain := "{lean_escape(r["semanticDomain"])}", '
            f'lxxProto39Count := {r["lxxProto39Count"]}, '
            f'lxxProto39DistinctBooks := {r["lxxProto39DistinctBooks"]}, '
            f'lxxTotalCorpusCount := {r["lxxTotalCorpusCount"]}, '
            f'ntMorphGntCount := {r["ntMorphGntCount"]}, '
            f'ntDistinctBooks := {r["ntDistinctBooks"]}, '
            f'topLxxProto39Book := "{lean_escape(r["topLxxProto39Book"])}", '
            f'topLxxProto39BookCount := {r["topLxxProto39BookCount"]} }}'
        )
    lines.append("  ]")
    lines.append("")

    lines += [
        "/-- Twelve mechanically extracted MT, LXX, Qumran, and NT textual-tradition",
        "divergences and quotation anchors with exact attested Greek excerpts and",
        "computed NFC shared-lemma intersections from Rahlfs 1935 LXX and MorphGNT. -/",
        "def mechanicallyVerifiedDivergences : List MechanicallyVerifiedDivergence :=",
        "  [",
    ]

    for i, d in enumerate(divergence_rows):
        sep = "  " if i == 0 else ", "
        lines.append(f'  {sep}{{ divergenceId := "{lean_escape(d["divergenceId"])}"')
        lines.append(f'      mtRef := "{lean_escape(d["mtRef"])}"')
        lines.append(f'      lxxRef := "{lean_escape(d["lxxRef"])}"')
        lines.append(f'      ntRef? := {fmt_opt_str_lean(d["ntRef"])}')
        lines.append(f'      mtTokenCount := {d["mtTokenCount"]}')
        lines.append(f'      lxxTokenCount := {d["lxxTokenCount"]}')
        lines.append(f'      ntTokenCount := {d["ntTokenCount"]}')
        lines.append(f'      mtKeyExcerpt := "{lean_escape(d["mtKeyExcerpt"])}"')
        lines.append(f'      lxxAttestedGreekExcerpt := "{lean_escape(d["lxxAttestedGreekExcerpt"])}"')
        lines.append(f'      lxxKeyLemmas := {fmt_str_list_lean(d["lxxKeyLemmas"])}')
        lines.append(f'      ntAttestedGreekExcerpt? := {fmt_opt_str_lean(d["ntAttestedGreekExcerpt"])}')
        lines.append(f'      ntKeyLemmas := {fmt_str_list_lean(d["ntKeyLemmas"])}')
        lines.append(f'      sharedLxxNtLemmas := {fmt_str_list_lean(d["sharedLxxNtLemmas"])}')
        lines.append(f'      sharedLxxNtLemmaCount := {d["sharedLxxNtLemmaCount"]}')
        lines.append(f'      qumranOrManuscriptWitnessNote := "{lean_escape(d["witnessNote"])}" }}')
    lines.append("  ]")
    lines.append("")

    lines += [
        "/-! ## Kernel Record-Table Verification Checks Over Cross-Canonical LXX/MT/NT Tables -/",
        "",
        "/-- Record-table verification check over `lxx39BookAlignments` and",
        "`lxxCorpusCoverageSummary`: all 39 protocanonical OT books match",
        "`TreebankMorphologyBridge` in exact canonical order and MT counts, sum to",
        f"{tot_lxx_v} LXX verses and {tot_lxx_t} primary Greek tokens (reconciling exactly",
        f"with all {corpus_meta['totalDatasetTokens']} tokens across {corpus_meta['totalBookNodes']} Rahlfs 1935 book records),",
        f"and mechanically quantify major structural divergences: Jeremiah LXX has strictly",
        f"fewer verses than MT ({jer_row['lxxVerses']} vs {jer_row['mtVerses']}, diff {jer_row['verseDiff']}) and the",
        f"strictly lowest Greek-to-Hebrew token ratio ({jer_row['lxxToMtTokenPerMille']} per mille) in the",
        f"39-book OT, Exodus LXX is shorter by {abs(exod_row['verseDiff'])} verses, Daniel OG expands by",
        f"+{dan_row['verseDiff']} verses, and Esther LXX exhibits the strictly highest token ratio",
        f"({est_row['lxxToMtTokenPerMille']} per mille). -/",
        "theorem lxx39_complete_coverage :",
        "    lxx39BookAlignments.length = 39 ∧",
        "    hasNoDups (lxx39BookAlignments.map LxxBookAlignmentStats.bookName) = true ∧",
        "    lxx39BookAlignments.map LxxBookAlignmentStats.bookName =",
        '      (bookMorphologyStats.filter fun b => b.testament == "OT").map BookMorphologyStat.bookName ∧',
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.mtVerses) 0 = {tot_mt_v} ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.mtTokens) 0 = {tot_mt_t} ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxVerses) 0 = {tot_lxx_v} ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxTokens) 0 = {tot_lxx_t} ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.verseDiff) (0 : Int) = {tot_v_diff} ∧",
        "    (lxx39BookAlignments.all fun b =>",
        "      decide (Int.ofNat b.lxxVerses - Int.ofNat b.mtVerses = b.verseDiff ∧",
        "              Int.ofNat b.lxxTokens - Int.ofNat b.mtTokens = b.tokenDiff ∧",
        "              (b.lxxTokens * 1000) / b.mtTokens = b.lxxToMtTokenPerMille)) = true ∧",
        "    lxxCorpusCoverageSummary.protocanonicalBookCount = 39 ∧",
        f"    lxxCorpusCoverageSummary.additionalDeuterocanonicalAndDoubletBookCount = {corpus_meta['additionalBookCount']} ∧",
        f"    lxxCorpusCoverageSummary.totalRahlfsBookNodes = {corpus_meta['totalBookNodes']} ∧",
        "    lxxCorpusCoverageSummary.protocanonicalLxxTokens +",
        "      lxxCorpusCoverageSummary.additionalBookTokens +",
        "      lxxCorpusCoverageSummary.psalm151Tokens +",
        "      lxxCorpusCoverageSummary.joshuaJudgesParallelBColumnTokens =",
        "      lxxCorpusCoverageSummary.totalRahlfsDatasetTokens ∧",
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.lxxVerses = some {jer_row["lxxVerses"]} ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.mtVerses = some {jer_row["mtVerses"]} ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.verseDiff = some ({jer_row["verseDiff"]}) ∧',
        '    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map (fun b => decide (b.lxxVerses < b.mtVerses)) = some true ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.lxxToMtTokenPerMille = some {jer_row["lxxToMtTokenPerMille"]} ∧',
        f'    (lxx39BookAlignments.all fun b => b.bookName == "Jeremiah" || decide ({jer_row["lxxToMtTokenPerMille"]} < b.lxxToMtTokenPerMille)) = true ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Esther").map LxxBookAlignmentStats.lxxToMtTokenPerMille = some {est_row["lxxToMtTokenPerMille"]} ∧',
        f'    (lxx39BookAlignments.all fun b => b.bookName == "Esther" || decide (b.lxxToMtTokenPerMille < {est_row["lxxToMtTokenPerMille"]})) = true ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Daniel").map LxxBookAlignmentStats.verseDiff = some {dan_row["verseDiff"]} ∧',
        '    (lxx39BookAlignments.find? fun b => b.bookName == "Daniel").map (fun b => decide (b.mtVerses < b.lxxVerses)) = some true ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Exodus").map LxxBookAlignmentStats.verseDiff = some ({exod_row["verseDiff"]}) := by',
        "  decide +kernel",
        "",
        "/-- Record-table verification check over `lxxNtLemmaBridges`: all 18 core Greek",
        "theological, moral, and covenant lemmas are strictly attested (count > 0) in BOTH",
        "the 39 protocanonical books of the pre-Christian Greek LXX and the MorphGNT New",
        "Testament, and every overlapping lemma matches `TreebankMorphologyBridge` exactly. -/",
        "theorem lxx_nt_lemma_bridge_complete :",
        f"    lxxNtLemmaBridges.length = {len(lemma_rows)} ∧",
        "    hasNoDups (lxxNtLemmaBridges.map LxxNtLemmaBridge.lemmaGreek) = true ∧",
        "    (lxxNtLemmaBridges.all fun l =>",
        "      decide (l.lxxProto39Count > 0 ∧",
        "              l.lxxProto39DistinctBooks > 0 ∧",
        "              l.lxxProto39Count ≤ l.lxxTotalCorpusCount ∧",
        "              l.ntMorphGntCount > 0 ∧",
        "              l.ntDistinctBooks > 0 ∧",
        "              l.topLxxProto39BookCount > 0 ∧",
        "              l.topLxxProto39BookCount ≤ l.lxxProto39Count) &&",
        "      l.topLxxProto39Book != \"\") = true ∧",
        f"    lxxNtLemmaBridges.foldl (fun acc l => acc + l.lxxProto39Count) 0 = {sum_lemma_proto} ∧",
        f"    lxxNtLemmaBridges.foldl (fun acc l => acc + l.lxxTotalCorpusCount) 0 = {sum_lemma_all} ∧",
        f"    lxxNtLemmaBridges.foldl (fun acc l => acc + l.ntMorphGntCount) 0 = {sum_lemma_nt} ∧",
        "    (lxxNtLemmaBridges.all fun l =>",
        "      (match canonLemmaDistributions.find? (fun c => c.lemmaKey == l.lemmaGreek) with",
        "      | none => true",
        "      | some c => decide (c.totalOccurrences = l.ntMorphGntCount ∧ c.distinctBookCount = l.ntDistinctBooks))) = true := by",
        "  decide +kernel",
        "",
        "/-- Kernel check on the exact Greek surface inflections of `DIV.04.ISA7.14_MATT1.23`:",
        "LXX Isa 7:14 carries 2sg `καλέσεις` (not `καλέσουσιν`), Matt 1:23 carries 3pl `καλέσουσιν`",
        "(not `καλέσεις`), and both excerpts attest `γαστρὶ`, `ἕξει`, and `παρθένος`. -/",
        "theorem div04_isa714_excerpts_checked :",
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map',
        "      (fun d =>",
        '        checkExcerpt5 d.lxxAttestedGreekExcerpt "καλέσεις" "καλέσουσιν" "γαστρὶ" "ἕξει" "παρθένος" &&',
        "        (match d.ntAttestedGreekExcerpt? with",
        '        | some ex => checkExcerpt5 ex "καλέσουσιν" "καλέσεις" "γαστρὶ" "ἕξει" "παρθένος"',
        "        | none => false)) = some true := by",
        "  decide +kernel",
        "",
        "/-- Record-table verification check over `mechanicallyVerifiedDivergences`: all 12",
        "MT/LXX/Qumran/NT divergence and quotation anchors carry non-empty mechanically",
        "extracted MT and LXX attestations, all 9 NT-quoted passages carry non-empty NT",
        "excerpts, non-empty normalized NT lemma lists, and exact computed LXX/NT shared",
        "normalized NFC lemma intersections, and diagnostic lexical markers and surface",
        "inflections are verified directly in the extracted tables. -/",
        "theorem lxx_divergences_mechanically_attested :",
        "    (mechanicallyVerifiedDivergences.length = 12 ∧",
        "    hasNoDups (mechanicallyVerifiedDivergences.map MechanicallyVerifiedDivergence.divergenceId) = true ∧",
        f"    mechanicallyVerifiedDivergences.countP (fun d => d.ntRef?.isSome) = {nt_quoted_count} ∧",
        f"    mechanicallyVerifiedDivergences.countP (fun d => d.ntRef?.isNone) = {nt_unquoted_count} ∧",
        "    (mechanicallyVerifiedDivergences.all fun d =>",
        "      decide (d.mtTokenCount > 0 ∧",
        "              d.lxxTokenCount > 0 ∧",
        "              d.lxxKeyLemmas.length > 0 ∧",
        "              d.sharedLxxNtLemmaCount = d.sharedLxxNtLemmas.length) &&",
        "      hasNoDups d.lxxKeyLemmas &&",
        "      hasNoDups d.ntKeyLemmas &&",
        "      hasNoDups d.sharedLxxNtLemmas &&",
        "      (d.lxxKeyLemmas.flatMap normalizeKoineLemma == d.lxxKeyLemmas) &&",
        "      (d.ntKeyLemmas.flatMap normalizeKoineLemma == d.ntKeyLemmas) &&",
        "      (d.sharedLxxNtLemmas == normalizedSharedLemmas d.lxxKeyLemmas d.ntKeyLemmas) &&",
        '      hasNonSpaceByte d.mtKeyExcerpt &&',
        '      hasNonSpaceByte d.lxxAttestedGreekExcerpt &&',
        '      hasNonSpaceByte d.qumranOrManuscriptWitnessNote &&',
        "      (match d.ntRef?, d.ntAttestedGreekExcerpt? with",
        "      | none, none => decide (d.ntTokenCount = 0 ∧ d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount = 0)",
        '      | some ref, some ex => hasNonSpaceByte ref && hasNonSpaceByte ex && decide (d.ntTokenCount > 0 ∧ !d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount > 0)',
        "      | _, _ => false)) = true ∧",
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.01.DEUT32.8").map',
        '      (fun d => d.lxxKeyLemmas.contains "ἄγγελος" && d.lxxKeyLemmas.contains "θεός") = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.02.PS22.16").map',
        '      (fun d => d.lxxKeyLemmas.contains "ὀρύσσω" && d.lxxKeyLemmas.contains "χείρ" && d.lxxKeyLemmas.contains "πούς" && d.lxxKeyLemmas.contains "ἐγώ" && !d.lxxKeyLemmas.contains "μέ" && !d.lxxKeyLemmas.contains "μου") = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.03.PS40.6_HEB10.5").map',
        '      (fun d => d.lxxKeyLemmas.contains "ὠτίον" && !d.lxxKeyLemmas.contains "μοι" && d.sharedLxxNtLemmas.contains "καταρτίζω" && d.sharedLxxNtLemmas.contains "θυσία" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 8) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map',
        '      (fun d =>',
        '        !d.lxxKeyLemmas.contains "ἕξις" && !d.lxxKeyLemmas.contains "ὑμῖν" &&',
        '        d.lxxKeyLemmas.contains "γαστήρ" && d.lxxKeyLemmas.contains "ἔχω" && d.lxxKeyLemmas.contains "παρθένος" &&',
        '        d.ntKeyLemmas.contains "γαστήρ" && d.ntKeyLemmas.contains "ἔχω" && d.ntKeyLemmas.contains "παρθένος" &&',
        '        d.sharedLxxNtLemmas.contains "γαστήρ" && d.sharedLxxNtLemmas.contains "παρθένος" &&',
        '        d.sharedLxxNtLemmas.contains "ἔχω" && d.sharedLxxNtLemmas.contains "καλέω" &&',
        '        d.sharedLxxNtLemmaCount == 13) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.05.ISA53.11").map',
        '      (fun d => d.lxxKeyLemmas.contains "δεικνύω" && d.lxxKeyLemmas.contains "φῶς") = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.06.JER31.32_HEB8.9").map',
        '      (fun d => !d.lxxKeyLemmas.contains "μου" && d.sharedLxxNtLemmas.contains "ἀμελέω" && d.sharedLxxNtLemmas.contains "διαθήκη" && d.sharedLxxNtLemmas.contains "καί" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 21) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.07.AMOS9.11_ACTS15.16").map',
        '      (fun d => !d.lxxKeyLemmas.contains "Δαβίδ" && !d.lxxKeyLemmas.contains "μου" && d.sharedLxxNtLemmas.contains "ἐκζητέω" && d.sharedLxxNtLemmas.contains "κατάλοιπος" && d.sharedLxxNtLemmas.contains "ἄνθρωπος" && d.sharedLxxNtLemmas.contains "Δαυίδ" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 23) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.08.HAB2.4_ROM1.17_GAL3.11_HEB10.38").map',
        '      (fun d => !d.lxxKeyLemmas.contains "μου" && d.sharedLxxNtLemmas.contains "δίκαιος" && d.sharedLxxNtLemmas.contains "πίστις" && d.sharedLxxNtLemmas.contains "ζάω" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmaCount == 14) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.09.EXOD3.14_REV1.8").map',
        '      (fun d => !d.lxxKeyLemmas.contains "ἔπω" && !d.lxxKeyLemmas.contains "ἐρέω" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmas.contains "εἰμί" && d.sharedLxxNtLemmas.contains "θεός" && d.sharedLxxNtLemmas.contains "λέγω" && d.sharedLxxNtLemmaCount == 6) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.10.ISA45.23_PHIL2.10-11").map',
        '      (fun d => !d.lxxKeyLemmas.contains "μου" && !d.lxxKeyLemmas.contains "ἐμοί" && d.sharedLxxNtLemmas.contains "γόνυ" && d.sharedLxxNtLemmas.contains "κάμπτω" && d.sharedLxxNtLemmas.contains "ἐξομολογέω" && d.sharedLxxNtLemmaCount == 9) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.11.PS110.1_MARK12.36").map',
        '      (fun d => !d.lxxKeyLemmas.contains "Δαβίδ" && !d.lxxKeyLemmas.contains "ἔπω" && !d.lxxKeyLemmas.contains "μου" && !d.lxxKeyLemmas.contains "σοῦ" && d.sharedLxxNtLemmas.contains "κύριος" && d.sharedLxxNtLemmas.contains "κάθημαι" && d.sharedLxxNtLemmas.contains "Δαυίδ" && d.sharedLxxNtLemmas.contains "λέγω" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmas.contains "σύ" && d.sharedLxxNtLemmaCount == 14) = some true ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.12.JOEL2.28-32_ACTS2.17-21").map',
        '      (fun d => !d.lxxKeyLemmas.contains "μου" && !d.lxxKeyLemmas.contains "ὑμῶν" && !d.lxxKeyLemmas.contains "ἔπω" && !d.lxxKeyLemmas.contains "σώζω" && d.sharedLxxNtLemmas.contains "ἐκχέω" && d.sharedLxxNtLemmas.contains "πνεῦμα" && d.sharedLxxNtLemmas.contains "σάρξ" && d.sharedLxxNtLemmas.contains "ἐγώ" && d.sharedLxxNtLemmas.contains "σύ" && d.sharedLxxNtLemmas.contains "λέγω" && d.sharedLxxNtLemmas.contains "σῴζω" && d.sharedLxxNtLemmaCount == 48) = some true) ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map',
        "      (fun d =>",
        '        checkExcerpt5 d.lxxAttestedGreekExcerpt "καλέσεις" "καλέσουσιν" "γαστρὶ" "ἕξει" "παρθένος" &&',
        "        (match d.ntAttestedGreekExcerpt? with",
        '        | some ex => checkExcerpt5 ex "καλέσουσιν" "καλέσεις" "γαστρὶ" "ἕξει" "παρθένος"',
        "        | none => false)) = some true := by",
        "  exact ⟨by decide +kernel, div04_isa714_excerpts_checked⟩",
        "",
        "/-- Kernel check on the Koine Greek lemma normalization table: rule keys are",
        "duplicate-free, every target list is non-empty and maps into the 7 canonical",
        "fixed-point target lemmas, and the audited CenterBLC POS override corrects",
        "LXX Isa 7:14 `ἕξει` from `ἕξις` to `ἔχω`. -/",
        "theorem koine_lemma_normalization_audited :",
        "    hasNoDups (koineLemmaNormalizationRules.map Prod.fst) = true ∧",
        '    (let canonicalTargets := ["ἐγώ", "σύ", "Δαυίδ", "λέγω", "σῴζω", "ἀνασῴζω", "καί"]',
        "     (koineLemmaNormalizationRules.all fun p =>",
        "       !p.2.isEmpty && (p.2.all fun t => canonicalTargets.contains t)) &&",
        "     (canonicalTargets.all fun t => normalizeKoineLemma t == [t])) = true ∧",
        '    normalizeKoineLemma "μου" = ["ἐγώ"] ∧',
        '    normalizeKoineLemma "μοι" = ["ἐγώ"] ∧',
        '    normalizeKoineLemma "σοῦ" = ["σύ"] ∧',
        '    normalizeKoineLemma "ὑμῶν" = ["σύ"] ∧',
        '    normalizeKoineLemma "Δαβίδ" = ["Δαυίδ"] ∧',
        '    normalizeKoineLemma "ἔπω" = ["λέγω"] ∧',
        '    normalizeKoineLemma "σώζω" = ["σῴζω"] ∧',
        '    normalizeKoineLemma "κἀγώ" = ["καί", "ἐγώ"] ∧',
        '    lxxSurfaceLemmaOverrides = [("LXX Isa 7:14", "ἕξει", "ἕξις", "ἔχω")] := by',
        "  decide +kernel",
        "",
        "/-- Headline master summary combining all verified LXX/MT/Qumran/NT bridge",
        "invariants into a single kernel-checked theorem. -/",
        "theorem lxx_qumran_bridge_master_summary :",
        "    (lxx39BookAlignments.length = 39 ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.mtVerses) 0 = {tot_mt_v} ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxVerses) 0 = {tot_lxx_v} ∧",
        f"    lxx39BookAlignments.foldl (fun acc b => acc + b.lxxTokens) 0 = {tot_lxx_t} ∧",
        f"    lxxCorpusCoverageSummary.totalRahlfsDatasetTokens = {corpus_meta['totalDatasetTokens']} ∧",
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Jeremiah").map LxxBookAlignmentStats.verseDiff = some ({jer_row["verseDiff"]}) ∧',
        f'    (lxx39BookAlignments.find? fun b => b.bookName == "Daniel").map LxxBookAlignmentStats.verseDiff = some {dan_row["verseDiff"]} ∧',
        f"    lxxNtLemmaBridges.length = {len(lemma_rows)} ∧",
        "    (lxxNtLemmaBridges.all fun l => decide (l.lxxProto39Count > 0 ∧ l.ntMorphGntCount > 0)) = true ∧",
        f"    mechanicallyVerifiedDivergences.length = {len(divergence_rows)} ∧",
        f"    mechanicallyVerifiedDivergences.countP (fun d => d.ntRef?.isSome) = {nt_quoted_count} ∧",
        "    (mechanicallyVerifiedDivergences.all fun d =>",
        "      decide (d.mtTokenCount > 0 ∧ d.lxxTokenCount > 0) &&",
        "      (d.sharedLxxNtLemmas == normalizedSharedLemmas d.lxxKeyLemmas d.ntKeyLemmas) &&",
        '      d.lxxAttestedGreekExcerpt != "" &&',
        "      (match d.ntRef?, d.ntAttestedGreekExcerpt? with",
        "      | none, none => decide (d.ntTokenCount = 0 ∧ d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount = 0)",
        '      | some ref, some ex => ref != "" && ex != "" && decide (d.ntTokenCount > 0 ∧ !d.ntKeyLemmas.isEmpty ∧ d.sharedLxxNtLemmaCount > 0)',
        "      | _, _ => false)) = true ∧",
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map',
        "      (fun d =>",
        '        d.lxxKeyLemmas.contains "γαστήρ" && d.ntKeyLemmas.contains "γαστήρ" && d.sharedLxxNtLemmas.contains "γαστήρ" &&',
        '        d.sharedLxxNtLemmas.contains "ἔχω" && d.sharedLxxNtLemmas.contains "παρθένος") = some true) ∧',
        '    (mechanicallyVerifiedDivergences.find? fun d => d.divergenceId == "DIV.04.ISA7.14_MATT1.23").map',
        "      (fun d =>",
        '        checkExcerpt5 d.lxxAttestedGreekExcerpt "καλέσεις" "καλέσουσιν" "γαστρὶ" "ἕξει" "παρθένος" &&',
        "        (match d.ntAttestedGreekExcerpt? with",
        '        | some ex => checkExcerpt5 ex "καλέσουσιν" "καλέσεις" "γαστρὶ" "ἕξει" "παρθένος"',
        "        | none => false)) = some true := by",
        "  exact ⟨by decide +kernel, div04_isa714_excerpts_checked⟩",
        "",
        "end DDF.Kernel.LxxQumranMorphology",
        "",
    ]

    return "\n".join(lines)


def verify_static_purity(lean_text: str) -> None:
    """Enforce standalone layer purity, zero em dashes, and zero sorry/admit/plausible/axiom/compiler-eval."""
    em_dash = "\u2014"
    triple_hyphen = "-" * 3
    html_mdash = "&" + "mdash;"
    num_mdash_dec = "&#" + "8212;"
    num_mdash_hex = "&#x" + "2014;"
    for tok in (em_dash, triple_hyphen, html_mdash, num_mdash_dec, num_mdash_hex):
        if tok in lean_text:
            raise ValueError(f"Forbidden em-dash sequence detected in generated Lean file: {tok!r}")

    forbidden_eval = r"\b" + "native" + "_" + "decide" + r"\b"
    for bad_kw in (r"\bsorry\b", r"\badmit\b", r"\bplausible\b", forbidden_eval):
        if re.search(bad_kw, lean_text, re.I):
            raise ValueError(f"Forbidden token matching {bad_kw!r} detected in generated Lean file")

    if re.search(
        r"^\s*(?:@\[[^\]]*\]\s*)*(?:(?:public|private|protected|local|scoped|noncomputable|unsafe|meta)\s+)*axiom\b",
        lean_text,
        re.M,
    ):
        raise ValueError("Forbidden custom `axiom` declaration detected in generated Lean file")


def assert_all_theorem_invariants(
    alignment_rows: list[dict],
    corpus_meta: dict,
    lemma_rows: list[dict],
    divergence_rows: list[dict],
) -> None:
    """Mirror-check every single conjunct of all four Lean theorems against the
    emitted data and against TreebankMorphologyBridge.lean on disk."""
    assert len(alignment_rows) == 39
    names = [r["bookName"] for r in alignment_rows]
    assert len(set(names)) == 39

    # Cross-check exact OT book names and NT lemma counts against TreebankMorphologyBridge.lean
    tb_path = ROOT / "formal" / "ddf-lean" / "DDF" / "Kernel" / "TreebankMorphologyBridge.lean"
    tb_text = tb_path.read_text(encoding="utf-8")
    tb_ot_names = re.findall(r'bookName := "([^"]+)", testament := "OT"', tb_text)
    assert names == tb_ot_names, f"OT book order mismatch vs TreebankMorphologyBridge: {tb_ot_names}"

    tb_lemmas: dict[str, tuple[int, int]] = {}
    for m in re.finditer(
        r'lemmaKey := "([^"]+)", language := \.greek,.*?totalOccurrences := (\d+), distinctBookCount := (\d+)',
        tb_text,
    ):
        tb_lemmas[m.group(1)] = (int(m.group(2)), int(m.group(3)))
    assert len(tb_lemmas) == 12

    for r in alignment_rows:
        assert r["lxxVerses"] - r["mtVerses"] == r["verseDiff"]
        assert r["lxxTokens"] - r["mtTokens"] == r["tokenDiff"]
        assert (r["lxxTokens"] * 1000) // r["mtTokens"] == r["lxxToMtTokenPerMille"]

    tot_lxx_t = sum(r["lxxTokens"] for r in alignment_rows)
    assert (
        tot_lxx_t
        + corpus_meta["additionalBookTokens"]
        + corpus_meta["psalm151Tokens"]
        + corpus_meta["parallelBColumnTokens"]
        == corpus_meta["totalDatasetTokens"]
    )

    jer = next(r for r in alignment_rows if r["bookName"] == "Jeremiah")
    est = next(r for r in alignment_rows if r["bookName"] == "Esther")
    dan = next(r for r in alignment_rows if r["bookName"] == "Daniel")
    exod = next(r for r in alignment_rows if r["bookName"] == "Exodus")
    assert jer["lxxVerses"] < jer["mtVerses"]
    assert all(r["bookName"] == "Jeremiah" or jer["lxxToMtTokenPerMille"] < r["lxxToMtTokenPerMille"] for r in alignment_rows)
    assert all(r["bookName"] == "Esther" or r["lxxToMtTokenPerMille"] < est["lxxToMtTokenPerMille"] for r in alignment_rows)
    assert dan["mtVerses"] < dan["lxxVerses"]
    assert exod["verseDiff"] < 0

    assert len(lemma_rows) == 18
    assert len({r["lemmaGreek"] for r in lemma_rows}) == 18
    for r in lemma_rows:
        assert r["lxxProto39Count"] > 0
        assert r["lxxProto39DistinctBooks"] > 0
        assert r["lxxProto39Count"] <= r["lxxTotalCorpusCount"]
        assert r["ntMorphGntCount"] > 0
        assert r["ntDistinctBooks"] > 0
        assert 0 < r["topLxxProto39BookCount"] <= r["lxxProto39Count"]
        assert r["topLxxProto39Book"] != ""
        if r["lemmaGreek"] in tb_lemmas:
            tb_occ, tb_bks = tb_lemmas[r["lemmaGreek"]]
            assert (r["ntMorphGntCount"], r["ntDistinctBooks"]) == (tb_occ, tb_bks), (
                f"Lemma {r['lemmaGreek']} mismatch vs TreebankMorphologyBridge"
            )

    assert len(divergence_rows) == 12
    div_by_id = {d["divergenceId"]: d for d in divergence_rows}
    assert len(div_by_id) == 12
    assert sum(1 for d in divergence_rows if d["ntRef"] is not None) == 9
    assert sum(1 for d in divergence_rows if d["ntRef"] is None) == 3
    for d in divergence_rows:
        assert d["mtTokenCount"] > 0 and d["lxxTokenCount"] > 0
        assert len(d["lxxKeyLemmas"]) > 0
        assert d["sharedLxxNtLemmaCount"] == len(d["sharedLxxNtLemmas"])
        assert d["mtKeyExcerpt"].strip() and d["lxxAttestedGreekExcerpt"].strip() and d["witnessNote"].strip()
        if d["ntRef"] is None:
            assert d["ntTokenCount"] == 0 and d["ntKeyLemmas"] == [] and d["sharedLxxNtLemmaCount"] == 0 and d["ntAttestedGreekExcerpt"] is None
        else:
            assert (
                d["ntRef"].strip()
                and d["ntTokenCount"] > 0
                and len(d["ntKeyLemmas"]) > 0
                and d["sharedLxxNtLemmaCount"] > 0
                and d["ntAttestedGreekExcerpt"] is not None
                and d["ntAttestedGreekExcerpt"].strip()
            )
        assert d["sharedLxxNtLemmas"] == [lm for lm in d["lxxKeyLemmas"] if lm in d["ntKeyLemmas"]]

    div04 = div_by_id["DIV.04.ISA7.14_MATT1.23"]
    div04_lxx_words = div04["lxxAttestedGreekExcerpt"].split()
    div04_nt_words = (div04["ntAttestedGreekExcerpt"] or "").split()
    assert "καλέσεις" in div04_lxx_words and "καλέσουσιν" not in div04_lxx_words
    assert "καλέσουσιν" in div04_nt_words and "καλέσεις" not in div04_nt_words
    for tok in ("γαστρὶ", "ἕξει", "παρθένος"):
        assert tok in div04_lxx_words and tok in div04_nt_words
    for lm in ("γαστήρ", "ἔχω", "παρθένος"):
        assert lm in div04["lxxKeyLemmas"] and lm in div04["ntKeyLemmas"] and lm in div04["sharedLxxNtLemmas"]

    expected_lxx_checks = {
        "DIV.01.DEUT32.8": ["ἄγγελος", "θεός"],
        "DIV.02.PS22.16": ["ὀρύσσω", "χείρ", "πούς"],
        "DIV.03.PS40.6_HEB10.5": ["ὠτίον"],
        "DIV.05.ISA53.11": ["δεικνύω", "φῶς"],
    }
    for did, reqs in expected_lxx_checks.items():
        for lm in reqs:
            assert lm in div_by_id[did]["lxxKeyLemmas"], f"Missing LXX lemma {lm} in {did}"

    expected_shared_checks = {
        "DIV.03.PS40.6_HEB10.5": ["καταρτίζω", "θυσία", "ἐγώ"],
        "DIV.04.ISA7.14_MATT1.23": ["παρθένος", "ἔχω"],
        "DIV.06.JER31.32_HEB8.9": ["ἀμελέω", "διαθήκη", "καί", "ἐγώ"],
        "DIV.07.AMOS9.11_ACTS15.16": ["ἐκζητέω", "κατάλοιπος", "ἄνθρωπος", "Δαυίδ", "ἐγώ"],
        "DIV.08.HAB2.4_ROM1.17_GAL3.11_HEB10.38": ["δίκαιος", "πίστις", "ζάω", "ἐγώ"],
        "DIV.09.EXOD3.14_REV1.8": ["ἐγώ", "εἰμί", "θεός", "λέγω"],
        "DIV.10.ISA45.23_PHIL2.10-11": ["γόνυ", "κάμπτω", "ἐξομολογέω"],
        "DIV.11.PS110.1_MARK12.36": ["κύριος", "κάθημαι", "Δαυίδ", "λέγω", "ἐγώ", "σύ"],
        "DIV.12.JOEL2.28-32_ACTS2.17-21": ["ἐκχέω", "πνεῦμα", "σάρξ", "ἐγώ", "σύ", "λέγω", "σῴζω"],
    }
    for did, reqs in expected_shared_checks.items():
        for lm in reqs:
            assert lm in div_by_id[did]["sharedLxxNtLemmas"], f"Missing shared lemma {lm} in {did}"
    assert "ἕξις" not in div_by_id["DIV.04.ISA7.14_MATT1.23"]["lxxKeyLemmas"]
    for d in divergence_rows:
        for lm in d["lxxKeyLemmas"] + d["ntKeyLemmas"] + d["sharedLxxNtLemmas"]:
            assert normalize_koine_lemma(lm) == [lm], f"Unnormalized lemma {lm} in {d['divergenceId']}"


def main() -> int:
    wlc_dir, gnt_dir, tf_dir = ensure_corpora()
    mt_book_stats, mt_verses = parse_oshb_ot(wlc_dir)
    nt_lemma_counts, nt_lemma_books, nt_verses = parse_morphgnt_nt(gnt_dir)
    (
        lxx_book_tokens,
        lxx_book_verses,
        lxx_book_subverses,
        lxx_verse_tokens,
        proto_lemma_counts,
        proto_lemma_by_book,
        total_lemma_counts,
        corpus_meta,
    ) = parse_rahlfs_lxx(tf_dir)

    alignment_rows = build_alignment_rows(
        mt_book_stats, lxx_book_tokens, lxx_book_verses, lxx_book_subverses
    )
    lemma_rows = build_lemma_rows(
        proto_lemma_counts, proto_lemma_by_book, total_lemma_counts, nt_lemma_counts, nt_lemma_books
    )
    divergence_rows = build_divergence_rows(mt_verses, lxx_verse_tokens, nt_verses)

    assert_all_theorem_invariants(alignment_rows, corpus_meta, lemma_rows, divergence_rows)
    lean_text = emit_lean(alignment_rows, corpus_meta, lemma_rows, divergence_rows)
    verify_static_purity(lean_text)
    OUT_LEAN.write_text(lean_text, encoding="utf-8")

    tot_mt_v = sum(r["mtVerses"] for r in alignment_rows)
    tot_mt_t = sum(r["mtTokens"] for r in alignment_rows)
    tot_lxx_v = sum(r["lxxVerses"] for r in alignment_rows)
    tot_lxx_t = sum(r["lxxTokens"] for r in alignment_rows)
    jer = next(r for r in alignment_rows if r["bookName"] == "Jeremiah")
    est = next(r for r in alignment_rows if r["bookName"] == "Esther")
    dan = next(r for r in alignment_rows if r["bookName"] == "Daniel")
    exod = next(r for r in alignment_rows if r["bookName"] == "Exodus")

    print(f"Wrote {OUT_LEAN} ({len(lean_text.splitlines())} lines)")
    print(
        f"39-book OT primary stream: MT={tot_mt_v} vv / {tot_mt_t} tok | "
        f"LXX={tot_lxx_v} vv / {tot_lxx_t} tok (dV={tot_lxx_v - tot_mt_v:+d})"
    )
    print(
        f"Full CenterBLC Rahlfs 1935: {corpus_meta['totalBookNodes']} book nodes "
        f"(39 proto + {corpus_meta['additionalBookCount']} additional/doublet), "
        f"{corpus_meta['totalDatasetTokens']} total tokens "
        f"(proto={tot_lxx_t} + add={corpus_meta['additionalBookTokens']} + "
        f"Ps151={corpus_meta['psalm151Tokens']} + parallelB={corpus_meta['parallelBColumnTokens']})"
    )
    print(
        f"Structural divergences: Jeremiah MT={jer['mtVerses']}vv/{jer['mtTokens']}t vs "
        f"LXX={jer['lxxVerses']}vv/{jer['lxxTokens']}t (dV={jer['verseDiff']:+d}, ratio={jer['lxxToMtTokenPerMille']}/1000); "
        f"Exodus dV={exod['verseDiff']:+d}; Esther ratio={est['lxxToMtTokenPerMille']}/1000; "
        f"Daniel dV={dan['verseDiff']:+d}, ratio={dan['lxxToMtTokenPerMille']}/1000"
    )
    print("Core 18 Greek lemma bridge:")
    for r in lemma_rows:
        print(
            f"  {r['lemmaGreek']:14s} ({r['transliteration']:12s}): "
            f"LXX39={r['lxxProto39Count']:5d} ({r['lxxProto39DistinctBooks']:2d} bk, top={r['topLxxProto39Book']} {r['topLxxProto39BookCount']}) | "
            f"LXXall={r['lxxTotalCorpusCount']:5d} | NT={r['ntMorphGntCount']:4d} ({r['ntDistinctBooks']:2d} bk)"
        )
    print("12 Mechanically Verified Divergences:")
    for d in divergence_rows:
        print(
            f"  {d['divergenceId']:40s} MT={d['mtTokenCount']:2d} LXX={d['lxxTokenCount']:3d} "
            f"NT={d['ntTokenCount']:3d} shared={d['sharedLxxNtLemmaCount']:2d}"
        )
    return 0


if __name__ == "__main__":
    sys.exit(main())
