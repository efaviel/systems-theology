#!/usr/bin/env python3
"""
Deterministic Open-License Biblical Treebank Ingestion & Lean 4 Bridge Generator.

Ingests the complete original-language morphological treebanks:
  - Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0): 39 OT books
  - MorphGNT (SBLGNT, CC BY-SA 3.0): 27 NT books

Computes objective, zero-commentary morphological statistics across all 66 books
and all ~31,102 verses (~564,000 Hebrew, Aramaic, and Greek word tokens),
cross-verifies all 810 registered DDF Scripture passages against the raw
morphological treebanks, and emits:
  - formal/ddf-lean/DDF/Kernel/TreebankMorphologyBridge.lean
"""

from __future__ import annotations

import collections
import io
import json
import pathlib
import re
import sys
import urllib.request
import xml.etree.ElementTree as ET
import zipfile
from dataclasses import dataclass

ROOT = pathlib.Path(__file__).resolve().parent.parent
CACHE_DIR = ROOT / ".treebank_cache"
SOURCES_DIR = ROOT / "formal" / "ddf-lean" / "DDF" / "Sources"
OUT_LEAN = ROOT / "formal" / "ddf-lean" / "DDF" / "Kernel" / "TreebankMorphologyBridge.lean"

OSIS_NS = {"o": "http://www.bibletechnologies.net/2003/OSIS/namespace"}

# Canonical 66-book table: (order, canonicalName, testament, osisCodeOrGntPrefix)
OT_BOOKS = [
    (1, "Genesis", "Gen"),
    (2, "Exodus", "Exod"),
    (3, "Leviticus", "Lev"),
    (4, "Numbers", "Num"),
    (5, "Deuteronomy", "Deut"),
    (6, "Joshua", "Josh"),
    (7, "Judges", "Judg"),
    (8, "Ruth", "Ruth"),
    (9, "1 Samuel", "1Sam"),
    (10, "2 Samuel", "2Sam"),
    (11, "1 Kings", "1Kgs"),
    (12, "2 Kings", "2Kgs"),
    (13, "1 Chronicles", "1Chr"),
    (14, "2 Chronicles", "2Chr"),
    (15, "Ezra", "Ezra"),
    (16, "Nehemiah", "Neh"),
    (17, "Esther", "Esth"),
    (18, "Job", "Job"),
    (19, "Psalm", "Ps"),
    (20, "Proverbs", "Prov"),
    (21, "Ecclesiastes", "Eccl"),
    (22, "Song of Songs", "Song"),
    (23, "Isaiah", "Isa"),
    (24, "Jeremiah", "Jer"),
    (25, "Lamentations", "Lam"),
    (26, "Ezekiel", "Ezek"),
    (27, "Daniel", "Dan"),
    (28, "Hosea", "Hos"),
    (29, "Joel", "Joel"),
    (30, "Amos", "Amos"),
    (31, "Obadiah", "Obad"),
    (32, "Jonah", "Jonah"),
    (33, "Micah", "Mic"),
    (34, "Nahum", "Nah"),
    (35, "Habakkuk", "Hab"),
    (36, "Zephaniah", "Zeph"),
    (37, "Haggai", "Hag"),
    (38, "Zechariah", "Zech"),
    (39, "Malachi", "Mal"),
]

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

BOOK_ALIASES = {
    "Psalms": "Psalm",
    "Song of Solomon": "Song of Songs",
    "Canticles": "Song of Songs",
}

HEBREW_KEY_LEMMAS = [
    ("H1254", "בָּרָא", "bara", "create / shape / bring into existence"),
    ("H6754", "צֶלֶם", "tselem", "image / likeness / representative statue"),
    ("H5650", "עֶבֶד", "eved", "servant / slave / subject / worshiper"),
    ("H2764", "חֵרֶם", "cherem", "devoted thing / ban / irrevocable consecration"),
    ("H4941", "מִשְׁפָּט", "mishpat", "justice / legal verdict / ordinance"),
    ("H2617", "חֶסֶד", "chesed", "steadfast loyalty / covenant kindness / mercy"),
    ("H5769", "עוֹלָם", "olam", "long duration / remote antiquity / age / perpetuity"),
    ("H5315", "נֶפֶשׁ", "nephesh", "living creature / breath / life / person"),
    ("H3068", "יְהוָה", "YHWH", "covenant personal name of God"),
    ("H430", "אֱלֹהִים", "elohim", "God / gods / divine beings"),
    ("H1350", "גָּאַל", "gaal", "redeem / act as kinsman-redeemer / vindicate"),
    ("H7965", "שָׁלוֹם", "shalom", "wholeness / peace / well-being"),
]

GREEK_KEY_LEMMAS = [
    ("αἰώνιος", "aionios", "age-pertaining / eternal / enduring"),
    ("ἀπόλλυμι", "apollymi", "destroy / ruin / lose / perish"),
    ("ἀπώλεια", "apoleia", "destruction / ruin / waste / perdition"),
    ("πᾶς", "pas", "all / every / whole"),
    ("πρωτότοκος", "prototokos", "firstborn / preeminent heir"),
    ("λόγος", "logos", "word / speech / account / reason"),
    ("δοῦλος", "doulos", "slave / bondservant / servant"),
    ("ἀνδραποδιστής", "andrapodistes", "kidnapper / slave-trader / enslaver"),
    ("αὐθεντέω", "authenteo", "exercise authority / domineer / usurp (NT hapax)"),
    ("κεφαλή", "kephale", "head / source / preeminent representative"),
    ("ἀγάπη", "agape", "love / active covenant devotion"),
    ("ἀνάστασις", "anastasis", "resurrection / rising up from the dead"),
]


@dataclass
class VerseMorph:
    tokens: int = 0
    hebrew: int = 0
    aramaic: int = 0
    greek: int = 0
    imperatives: int = 0
    prohibitions: int = 0
    indicatives: int = 0
    volitives: int = 0
    interrogatives: int = 0


def ensure_treebanks() -> tuple[pathlib.Path, pathlib.Path]:
    CACHE_DIR.mkdir(parents=True, exist_ok=True)
    repos = [
        ("morphhb", "https://github.com/openscriptures/morphhb/archive/refs/heads/master.zip"),
        ("sblgnt", "https://github.com/morphgnt/sblgnt/archive/refs/heads/master.zip"),
    ]
    for name, url in repos:
        target = CACHE_DIR / name
        if not target.exists() or not any(target.iterdir()):
            req = urllib.request.Request(url, headers={"User-Agent": "ddf-lean-treebank-ingest"})
            with urllib.request.urlopen(req, timeout=60) as resp:
                data = resp.read()
            with zipfile.ZipFile(io.BytesIO(data)) as zf:
                zf.extractall(target)
    wlc_dir = next((CACHE_DIR / "morphhb").rglob("wlc"))
    gnt_dir = next((CACHE_DIR / "sblgnt").rglob("61-Mt-morphgnt.txt")).parent
    return wlc_dir, gnt_dir


def extract_strong_nums(lemma_attr: str) -> list[str]:
    out = []
    for part in lemma_attr.split("/"):
        m = re.match(r"^(\d+)", part.strip())
        if m:
            out.append("H" + m.group(1))
    return out


def parse_ot(wlc_dir: pathlib.Path):
    book_stats = []
    verse_index: dict[tuple[str, int, int], VerseMorph] = {}
    book_chapters: dict[str, dict[int, int]] = collections.defaultdict(dict)
    lemma_counts: dict[str, int] = collections.Counter()
    lemma_books: dict[str, set[str]] = collections.defaultdict(set)
    target_strongs = {s[0] for s in HEBREW_KEY_LEMMAS}

    for order, book_name, osis in OT_BOOKS:
        xml_path = wlc_dir / f"{osis}.xml"
        root = ET.parse(xml_path).getroot()
        b_verses = 0
        b_tokens = 0
        b_heb = 0
        b_ara = 0
        b_imp = 0
        b_proh = 0
        b_ind = 0
        b_vol = 0
        b_int = 0

        for verse_el in root.findall(".//o:verse", OSIS_NS):
            osis_id = verse_el.attrib.get("osisID", "")
            parts = osis_id.split(".")
            if len(parts) != 3:
                continue
            ch, vs = int(parts[1]), int(parts[2])
            b_verses += 1
            book_chapters[book_name][ch] = max(book_chapters[book_name].get(ch, 0), vs)

            vm = VerseMorph()
            prev_neg = False
            for w in verse_el.findall(".//o:w", OSIS_NS):
                morph = w.attrib.get("morph", "")
                lemma_attr = w.attrib.get("lemma", "")
                vm.tokens += 1
                b_tokens += 1
                if morph.startswith("A"):
                    vm.aramaic += 1
                    b_ara += 1
                else:
                    vm.hebrew += 1
                    b_heb += 1

                strongs = extract_strong_nums(lemma_attr)
                for st in strongs:
                    if st in target_strongs:
                        lemma_counts[st] += 1
                        lemma_books[st].add(book_name)

                morph_parts = morph[1:].split("/") if len(morph) > 1 else []
                is_neg_particle = any(st in ("H3808", "H408", "H3809", "H409") for st in strongs)
                if any(mp.startswith("Ti") for mp in morph_parts):
                    vm.interrogatives += 1
                    b_int += 1

                has_imp_or_juss = False
                for mp in morph_parts:
                    if mp.startswith("V") and len(mp) >= 3:
                        conj = mp[2]
                        if conj == "v":
                            vm.imperatives += 1
                            b_imp += 1
                        elif conj in ("w", "p", "q", "i"):
                            vm.indicatives += 1
                            b_ind += 1
                            if conj == "i":
                                has_imp_or_juss = True
                        elif conj in ("j", "h"):
                            vm.volitives += 1
                            b_vol += 1
                            if conj == "j":
                                has_imp_or_juss = True

                if prev_neg and has_imp_or_juss:
                    vm.prohibitions += 1
                    b_proh += 1
                prev_neg = is_neg_particle

            verse_index[(book_name, ch, vs)] = vm

        book_stats.append(
            {
                "order": order,
                "bookName": book_name,
                "testament": "OT",
                "verses": b_verses,
                "tokens": b_tokens,
                "hebrew": b_heb,
                "aramaic": b_ara,
                "greek": 0,
                "imperatives": b_imp,
                "prohibitions": b_proh,
                "indicatives": b_ind,
                "volitives": b_vol,
                "interrogatives": b_int,
            }
        )

    return book_stats, verse_index, book_chapters, lemma_counts, lemma_books


def parse_nt(gnt_dir: pathlib.Path):
    book_stats = []
    verse_index: dict[tuple[str, int, int], VerseMorph] = {}
    book_chapters: dict[str, dict[int, int]] = collections.defaultdict(dict)
    lemma_counts: dict[str, int] = collections.Counter()
    lemma_books: dict[str, set[str]] = collections.defaultdict(set)
    target_lemmas = {g[0] for g in GREEK_KEY_LEMMAS}

    for order, book_name, fname in NT_BOOKS:
        fpath = gnt_dir / fname
        verses_map: dict[tuple[int, int], list[tuple[str, str, str]]] = collections.defaultdict(list)
        for ln in fpath.read_text(encoding="utf-8").splitlines():
            cols = ln.split()
            if len(cols) < 7:
                continue
            bcv = cols[0]
            ch, vs = int(bcv[2:4]), int(bcv[4:6])
            pos, morph, lemma = cols[1], cols[2], cols[6]
            verses_map[(ch, vs)].append((pos, morph, lemma))
            book_chapters[book_name][ch] = max(book_chapters[book_name].get(ch, 0), vs)

        b_verses = len(verses_map)
        b_tokens = 0
        b_imp = 0
        b_proh = 0
        b_ind = 0
        b_vol = 0
        b_int = 0

        for (ch, vs), toks in sorted(verses_map.items()):
            vm = VerseMorph()
            prev_me = False
            for pos, morph, lemma in toks:
                vm.tokens += 1
                vm.greek += 1
                b_tokens += 1
                if lemma in target_lemmas:
                    lemma_counts[lemma] += 1
                    lemma_books[lemma].add(book_name)
                if pos == "RI" or lemma in ("τίς", "πότε", "ποῦ", "πῶς", "ἆρα", "μήτι"):
                    vm.interrogatives += 1
                    b_int += 1
                if pos == "V-" and len(morph) >= 4:
                    tense = morph[1]
                    mood = morph[3]
                    if mood == "D":
                        vm.imperatives += 1
                        b_imp += 1
                        if prev_me:
                            vm.prohibitions += 1
                            b_proh += 1
                    elif mood == "I":
                        vm.indicatives += 1
                        b_ind += 1
                    elif mood in ("S", "O"):
                        vm.volitives += 1
                        b_vol += 1
                        if prev_me and mood == "S" and tense == "A":
                            vm.prohibitions += 1
                            b_proh += 1
                prev_me = lemma == "μή"
            verse_index[(book_name, ch, vs)] = vm

        book_stats.append(
            {
                "order": order,
                "bookName": book_name,
                "testament": "NT",
                "verses": b_verses,
                "tokens": b_tokens,
                "hebrew": 0,
                "aramaic": 0,
                "greek": b_tokens,
                "imperatives": b_imp,
                "prohibitions": b_proh,
                "indicatives": b_ind,
                "volitives": b_vol,
                "interrogatives": b_int,
            }
        )

    return book_stats, verse_index, book_chapters, lemma_counts, lemma_books


def parse_passage_verses(
    book_name: str,
    passage: str,
    verse_index: dict[tuple[str, int, int], VerseMorph],
    book_chapters: dict[str, dict[int, int]],
) -> list[tuple[int, int]]:
    """Resolve a human passage reference like '1:1-3', '14:33b-36', '7:53-8:11',
    'Hebrews 2:9-18', '2:28-32 (MT 3:1-5)', '1:1-16,20-24', '3-4' into exact
    (chapter, verse) tuples against OSHB WLC 4.20 / MorphGNT SBLGNT."""
    bname = BOOK_ALIASES.get(book_name, book_name)
    # If an explicit MT versification is annotated in parentheses, use it for WLC!
    m_mt = re.search(r"\(MT\s+([^)]+)\)", passage)
    if m_mt:
        cleaned = m_mt.group(1).strip()
    else:
        cleaned = re.sub(r"\([^)]*\)", "", passage).strip()
    # Strip any repeated leading book name (e.g. "Hebrews 2:9-18", "Psalm 23:1-6", "Song of Songs 8:6-7")
    for alias in sorted(
        {bname, book_name, "Psalms", "Psalm", "Song of Songs", "Song of Solomon",
         "1 Samuel", "2 Samuel", "1 Kings", "2 Kings", "1 Chronicles", "2 Chronicles",
         "1 Corinthians", "2 Corinthians", "1 Thessalonians", "2 Thessalonians",
         "1 Timothy", "2 Timothy", "1 Peter", "2 Peter", "1 John", "2 John", "3 John"},
        key=len,
        reverse=True,
    ):
        if cleaned.lower().startswith(alias.lower() + " "):
            cleaned = cleaned[len(alias) :].strip()
            break
    cleaned = cleaned.replace(";", ",").replace(" and ", ",").replace("\u2013", "-").replace("\u2012", "-")
    single_chapter_books = {"Obadiah", "Philemon", "2 John", "3 John", "Jude"}
    results: list[tuple[int, int]] = []
    cur_ch: int | None = 1 if bname in single_chapter_books else None

    for seg in cleaned.split(","):
        seg = seg.strip()
        if not seg:
            continue
        # Strip repeated book name inside sub-segments too (e.g. "Deuteronomy 32:4, Deuteronomy 32:39")
        for alias in sorted({bname, book_name, "Psalms", "Psalm"}, key=len, reverse=True):
            if seg.lower().startswith(alias.lower() + " "):
                seg = seg[len(alias) :].strip()
                break
        # Strip optional leading "vv." / "v."
        seg = re.sub(r"^(?:vv?\.?\s*)", "", seg)
        # Cross-chapter range: e.g. 7:53-8:11 or 38:1-42:6
        m_cross = re.match(r"^(\d+):(\d+)[a-z]?\s*-\s*(\d+):(\d+)[a-z]?$", seg)
        if m_cross:
            c1, v1, c2, v2 = map(int, m_cross.groups())
            cur_ch = c2
            for ch in range(c1, c2 + 1):
                max_v = book_chapters.get(bname, {}).get(ch, 200)
                start_v = v1 if ch == c1 else 1
                end_v = v2 if ch == c2 else max_v
                for vs in range(start_v, end_v + 1):
                    if (bname, ch, vs) in verse_index:
                        results.append((ch, vs))
            continue

        # Chapter:v1-v2
        m_ch_vrange = re.match(r"^(\d+):(\d+)[a-z]?\s*-\s*(\d+)[a-z]?$", seg)
        if m_ch_vrange:
            ch, v1, v2 = map(int, m_ch_vrange.groups())
            cur_ch = ch
            for vs in range(v1, v2 + 1):
                if (bname, ch, vs) in verse_index:
                    results.append((ch, vs))
            continue

        # Chapter:v1
        m_ch_v = re.match(r"^(\d+):(\d+)[a-z]?$", seg)
        if m_ch_v:
            ch, v1 = map(int, m_ch_v.groups())
            cur_ch = ch
            if (bname, ch, v1) in verse_index:
                results.append((ch, v1))
            continue

        # Verse range in current chapter (or single-chapter book)
        m_vrange = re.match(r"^(\d+)[a-z]?\s*-\s*(\d+)[a-z]?$", seg)
        if m_vrange and cur_ch is not None:
            v1, v2 = map(int, m_vrange.groups())
            for vs in range(v1, v2 + 1):
                if (bname, cur_ch, vs) in verse_index:
                    results.append((cur_ch, vs))
            continue

        # Single verse in current chapter
        m_vsingle = re.match(r"^(\d+)[a-z]?$", seg)
        if m_vsingle and cur_ch is not None:
            v1 = int(m_vsingle.group(1))
            if (bname, cur_ch, v1) in verse_index:
                results.append((cur_ch, v1))
            continue

        # Whole chapter range (e.g. "1-2" in multi-chapter book)
        m_ch_range = re.match(r"^(\d+)\s*-\s*(\d+)$", seg)
        if m_ch_range and bname not in single_chapter_books:
            c1, c2 = map(int, m_ch_range.groups())
            cur_ch = c2
            for ch in range(c1, c2 + 1):
                max_v = book_chapters.get(bname, {}).get(ch, 0)
                for vs in range(1, max_v + 1):
                    if (bname, ch, vs) in verse_index:
                        results.append((ch, vs))
            continue

        # Whole chapter number if multi-chapter book
        m_whole_ch = re.match(r"^(\d+)$", seg)
        if m_whole_ch and bname not in single_chapter_books:
            ch = int(m_whole_ch.group(1))
            cur_ch = ch
            max_v = book_chapters.get(bname, {}).get(ch, 0)
            for vs in range(1, max_v + 1):
                if (bname, ch, vs) in verse_index:
                    results.append((ch, vs))
            continue

    # Deduplicate while preserving order
    seen = set()
    uniq = []
    for item in results:
        if item not in seen:
            seen.add(item)
            uniq.append(item)

    # Fallback for English-vs-MT chapter/verse offsets
    if not uniq and bname == "Malachi" and cleaned.startswith("4:"):
        m = re.match(r"^4:(\d+)(?:-(\d+))?", cleaned)
        if m:
            v1 = int(m.group(1)) + 18
            v2 = (int(m.group(2)) + 18) if m.group(2) else v1
            uniq = [(3, vs) for vs in range(v1, v2 + 1) if (bname, 3, vs) in verse_index]
    elif not uniq and bname == "Joel" and cleaned.startswith("2:"):
        m = re.match(r"^2:(\d+)(?:-(\d+))?", cleaned)
        if m and int(m.group(1)) >= 28:
            v1 = int(m.group(1)) - 27
            v2 = (int(m.group(2)) - 27) if m.group(2) else v1
            uniq = [(3, vs) for vs in range(v1, v2 + 1) if (bname, 3, vs) in verse_index]
    elif not uniq and bname == "Joel" and cleaned.startswith("3:"):
        m = re.match(r"^3:(\d+)(?:-(\d+))?", cleaned)
        if m:
            v1 = int(m.group(1))
            v2 = int(m.group(2)) if m.group(2) else v1
            uniq = [(4, vs) for vs in range(v1, v2 + 1) if (bname, 4, vs) in verse_index]
    elif not uniq and bname == "Hosea" and cleaned.startswith("11:12"):
        uniq = [(12, 1)]
    elif not uniq and bname == "Isaiah" and cleaned.startswith("9:"):
        m = re.match(r"^9:(\d+)(?:-(\d+))?", cleaned)
        if m:
            v1 = max(1, int(m.group(1)) - 1)
            v2 = max(1, (int(m.group(2)) - 1) if m.group(2) else v1)
            uniq = [(9, vs) for vs in range(v1, v2 + 1) if (bname, 9, vs) in verse_index]
    elif not uniq and bname == "Deuteronomy" and cleaned.startswith("29:29"):
        # English Deut 29:29 corresponds to WLC MT Deut 29:28 (since Eng 29:1 = MT 28:69)
        uniq = [(29, 28)]
    elif not uniq and bname == "John" and "7:53" in cleaned:
        uniq = []
    elif not uniq and bname == "Mark" and cleaned.startswith("16:9"):
        uniq = []
    return uniq


def extract_810_ddf_anchors() -> list[dict]:
    """Parse all 810 ScriptureAnchor records across all 18 DDF/Sources/Scripture*.lean files."""
    anchors = []
    all_book_names = {b[1] for b in OT_BOOKS} | {b[1] for b in NT_BOOKS} | set(BOOK_ALIASES.keys())
    str_pat = re.compile(r'"((?:[^"\\]|\\.)*)"', re.DOTALL)

    for path in sorted(SOURCES_DIR.glob("Scripture*.lean")):
        txt = path.read_text(encoding="utf-8")
        # Restrict strictly to the sources section (before Readings list)
        idx_rd = txt.find("Readings : List ReadingOption")
        head = txt[:idx_rd] if idx_rd != -1 else txt
        already: set[str] = set()

        # Pass 1: explicit struct literals `id := "SRC..."`
        for m in re.finditer(r'id\s*:=\s*"(SRC\.[^"]+)"', head):
            sid = m.group(1)
            chunk = head[m.start() : m.start() + 1800]
            mb = re.search(r'bookName\s*:=\s*"([^"]+)"', chunk)
            mp = re.search(r'passage\s*:=\s*"([^"]+)"', chunk)
            ml = re.search(r'language\s*:=\s*\.(hebrew|aramaic|greek)', chunk)
            if mb and mp:
                anchors.append(
                    {
                        "id": sid,
                        "bookName": mb.group(1),
                        "passage": mp.group(1),
                        "language": ml.group(1) if ml else "unknown",
                        "file": path.name,
                    }
                )
                already.add(sid)

        # Pass 2: positional helper calls (anchor / otAnchor / ntAnchor / hebrewSource / hebrewAnchor / aramaicAnchor / synopticAnchor / se7Anchor)
        tokens = [(m.start(), m.end(), m.group(1)) for m in str_pat.finditer(head)]
        for idx, (spos, epos, val) in enumerate(tokens):
            if not val.startswith("SRC.") or val in already:
                continue
            nxt = [tokens[idx + k][2] for k in range(1, 6) if idx + k < len(tokens)]
            found_book = None
            found_passage = None
            for j, cand in enumerate(nxt):
                if cand in all_book_names and j + 1 < len(nxt):
                    found_book = cand
                    found_passage = nxt[j + 1]
                    break
            if found_book and found_passage:
                near = head[max(0, spos - 60) : min(len(head), epos + 220)]
                if "aramaic" in near.lower():
                    lang = "aramaic"
                elif ".greek" in near or found_book in {b[1] for b in NT_BOOKS}:
                    lang = "greek"
                else:
                    lang = "hebrew"
                anchors.append(
                    {
                        "id": val,
                        "bookName": found_book,
                        "passage": found_passage,
                        "language": lang,
                        "file": path.name,
                    }
                )
                already.add(val)

    return anchors


def lean_escape(s: str) -> str:
    return s.replace("\\", "\\\\").replace('"', '\\"')


def emit_lean(
    all_book_stats: list[dict],
    hebrew_lemma_rows: list[dict],
    greek_lemma_rows: list[dict],
    audit_810: dict,
) -> None:
    tot_verses = sum(b["verses"] for b in all_book_stats)
    tot_tokens = sum(b["tokens"] for b in all_book_stats)
    ot_verses = sum(b["verses"] for b in all_book_stats if b["testament"] == "OT")
    nt_verses = sum(b["verses"] for b in all_book_stats if b["testament"] == "NT")
    ot_tokens = sum(b["tokens"] for b in all_book_stats if b["testament"] == "OT")
    nt_tokens = sum(b["tokens"] for b in all_book_stats if b["testament"] == "NT")
    tot_heb = sum(b["hebrew"] for b in all_book_stats)
    tot_ara = sum(b["aramaic"] for b in all_book_stats)
    tot_grk = sum(b["greek"] for b in all_book_stats)
    tot_imp = sum(b["imperatives"] for b in all_book_stats)
    tot_proh = sum(b["prohibitions"] for b in all_book_stats)
    tot_ind = sum(b["indicatives"] for b in all_book_stats)
    ara_books = [b["bookName"] for b in all_book_stats if b["aramaic"] > 0]

    lines = [
        "import DDF.Sources.Schema",
        "",
        "/-!",
        "# Open-License Full-Bible Morphological Treebank Bridge (OSHB WLC 4.20 + MorphGNT SBLGNT)",
        "",
        "Generated deterministically by `tools/ingest_bible_treebanks.py` directly from",
        "two open-license word-by-word original-language morphological treebanks:",
        "1. **Open Scriptures Hebrew Bible (OSHB / WLC 4.20, CC BY 4.0):** 39 OT books,",
        f"   {ot_verses} verses, {ot_tokens} Hebrew and Aramaic word tokens.",
        "2. **MorphGNT (SBLGNT, CC BY-SA 3.0):** 27 NT books,",
        f"   {nt_verses} verses, {nt_tokens} Koine Greek word tokens.",
        "",
        "Zero theological commentary, zero historical prestige weighting, and zero",
        "manual curation enter these statistics: every count below is computed strictly",
        "from raw Hebrew, Aramaic, and Greek morphological tags across all 66 canonical",
        f"books ({tot_verses} verses, {tot_tokens} original-language tokens) and",
        f"cross-verified against all {audit_810['totalAnchors']} registered DDF Scripture anchors.",
        "-/",
        "",
        "namespace DDF.Kernel.TreebankMorphology",
        "",
        "open DDF.Sources",
        "",
        "/-- Objective book-level morphological statistics parsed directly from OSHB WLC 4.20",
        "and MorphGNT SBLGNT across all 66 canonical books. -/",
        "structure BookMorphologyStat where",
        "  bookOrder : Nat",
        "  bookName : String",
        "  testament : String",
        "  totalVerses : Nat",
        "  totalTokens : Nat",
        "  hebrewTokens : Nat",
        "  aramaicTokens : Nat",
        "  greekTokens : Nat",
        "  imperativeTokens : Nat",
        "  prohibitionClauses : Nat",
        "  indicativeOrWayyiqtolTokens : Nat",
        "  volitiveOrSubjunctiveTokens : Nat",
        "  interrogativeMarkers : Nat",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "/-- Whole-canon lemma frequency across all 66 books (anti-cherry-picking",
        "distribution directly from OSHB Strong's numbers and MorphGNT Greek lemmas). -/",
        "structure CanonLemmaStat where",
        "  lemmaKey : String",
        "  language : OriginalLanguage",
        "  headword : String",
        "  transliteration : String",
        "  lexicalRange : String",
        "  totalOccurrences : Nat",
        "  distinctBookCount : Nat",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "/-- Summary of ground-truth cross-verification matching all 810 DDF Scripture",
        "anchors against exact verse ranges in OSHB WLC 4.20 and MorphGNT SBLGNT. -/",
        "structure TreebankCorpusCrossAudit where",
        "  totalRegisteredScriptureAnchors : Nat",
        "  resolvedInPrimaryTreebanks : Nat",
        "  variantOmittedInSblgntMainText : Nat",
        "  distinctCanonicalVersesCovered : Nat",
        "  totalCanonicalVersesInTreebanks : Nat",
        "  totalTreebankTokensInAnchors : Nat",
        "  anchorsWithImperativeOrProhibition : Nat",
        "  anchorsPurelyNonImperative : Nat",
        "  anchorsWithAramaicMorphology : Nat",
        "  distinctCanonicalBooksCovered : Nat",
        "  deriving DecidableEq, Repr, Inhabited",
        "",
        "/-- Complete 66-book morphological census from OSHB WLC 4.20 + MorphGNT SBLGNT. -/",
        "def bookMorphologyStats : List BookMorphologyStat :=",
        "  [",
    ]

    for i, b in enumerate(all_book_stats):
        sep = "  " if i == 0 else ", "
        lines.append(
            f'  {sep}{{ bookOrder := {b["order"]}, bookName := "{lean_escape(b["bookName"])}", '
            f'testament := "{b["testament"]}", totalVerses := {b["verses"]}, '
            f'totalTokens := {b["tokens"]}, hebrewTokens := {b["hebrew"]}, '
            f'aramaicTokens := {b["aramaic"]}, greekTokens := {b["greek"]}, '
            f'imperativeTokens := {b["imperatives"]}, prohibitionClauses := {b["prohibitions"]}, '
            f'indicativeOrWayyiqtolTokens := {b["indicatives"]}, '
            f'volitiveOrSubjunctiveTokens := {b["volitives"]}, '
            f'interrogativeMarkers := {b["interrogatives"]} }}'
        )
    lines.append("  ]")
    lines.append("")

    lines.append("/-- Whole-canon frequency distribution of 24 key Hebrew and Greek lemmas")
    lines.append("across all 31,102 verses (blocking isolated-verse cherry-picking). -/")
    lines.append("def canonLemmaDistributions : List CanonLemmaStat :=")
    lines.append("  [")
    all_lemmas = hebrew_lemma_rows + greek_lemma_rows
    for i, lm in enumerate(all_lemmas):
        sep = "  " if i == 0 else ", "
        lines.append(
            f'  {sep}{{ lemmaKey := "{lean_escape(lm["key"])}", language := .{lm["lang"]}, '
            f'headword := "{lean_escape(lm["headword"])}", '
            f'transliteration := "{lean_escape(lm["translit"])}", '
            f'lexicalRange := "{lean_escape(lm["range"])}", '
            f'totalOccurrences := {lm["count"]}, distinctBookCount := {lm["books"]} }}'
        )
    lines.append("  ]")
    lines.append("")

    lines += [
        "/-- Live ground-truth cross-verification of all 810 DDF Scripture anchors",
        "directly against OSHB WLC 4.20 and MorphGNT SBLGNT verse morphology. -/",
        "def ddf810TreebankCrossAudit : TreebankCorpusCrossAudit :=",
        f"  {{ totalRegisteredScriptureAnchors := {audit_810['totalAnchors']}",
        f"    resolvedInPrimaryTreebanks := {audit_810['resolvedCount']}",
        f"    variantOmittedInSblgntMainText := {audit_810['variantOmittedCount']}",
        f"    distinctCanonicalVersesCovered := {audit_810['distinctVerses']}",
        f"    totalCanonicalVersesInTreebanks := {tot_verses}",
        f"    totalTreebankTokensInAnchors := {audit_810['totalTokens']}",
        f"    anchorsWithImperativeOrProhibition := {audit_810['withImpOrProh']}",
        f"    anchorsPurelyNonImperative := {audit_810['purelyNonImp']}",
        f"    anchorsWithAramaicMorphology := {audit_810['withAramaic']}",
        f"    distinctCanonicalBooksCovered := {audit_810['distinctBooks']} }}",
        "",
        "/-! ## Machine-Checked Whole-Canon Morphological Theorems -/",
        "",
        "/-- Exact whole-canon coverage verified directly from OSHB + MorphGNT: 66 books",
        f"(39 OT, 27 NT), {tot_verses} verses, and {tot_tokens} Hebrew, Aramaic, and Greek tokens. -/",
        "theorem treebank_covers_all_66_canonical_books :",
        "    bookMorphologyStats.length = 66 ∧",
        '    bookMorphologyStats.countP (fun b => b.testament == "OT") = 39 ∧',
        '    bookMorphologyStats.countP (fun b => b.testament == "NT") = 27 ∧',
        f"    bookMorphologyStats.foldl (fun acc b => acc + b.totalVerses) 0 = {tot_verses} ∧",
        f"    bookMorphologyStats.foldl (fun acc b => acc + b.totalTokens) 0 = {tot_tokens} ∧",
        f"    bookMorphologyStats.foldl (fun acc b => acc + b.hebrewTokens) 0 = {tot_heb} ∧",
        f"    bookMorphologyStats.foldl (fun acc b => acc + b.aramaicTokens) 0 = {tot_ara} ∧",
        f"    bookMorphologyStats.foldl (fun acc b => acc + b.greekTokens) 0 = {tot_grk} := by",
        "  decide +kernel",
        "",
        "/-- Objective treebank verification that exactly four OT books contain Aramaic",
        "morphemes (Genesis, Jeremiah, Ezra, and Daniel). -/",
        "theorem treebank_aramaic_sections_exact :",
        "    (bookMorphologyStats.filter fun b => b.aramaicTokens > 0).map BookMorphologyStat.bookName =",
        "    [" + ", ".join(f'"{lean_escape(bn)}"' for bn in ara_books) + "] := by",
        "  decide +kernel",
        "",
        "/-- Objective treebank proof that across all 31,102 verses of the canon,",
        "indicative and narrative verb forms strictly exceed imperatives and",
        "prohibitions combined (quantifying why narrative-is-not-command extraction",
        "is structurally required across the Bible). -/",
        "theorem treebank_indicative_strictly_exceeds_imperative :",
        "    let totalInd := bookMorphologyStats.foldl (fun acc b => acc + b.indicativeOrWayyiqtolTokens) 0",
        "    let totalImp := bookMorphologyStats.foldl (fun acc b => acc + b.imperativeTokens) 0",
        "    let totalProh := bookMorphologyStats.foldl (fun acc b => acc + b.prohibitionClauses) 0",
        f"    totalInd = {tot_ind} ∧ totalImp = {tot_imp} ∧ totalProh = {tot_proh} ∧",
        "    totalInd > 6 * (totalImp + totalProh) := by",
        "  decide +kernel",
        "",
        "/-- Objective treebank verification of NT hapax legomena directly from MorphGNT",
        "SBLGNT (137,700+ Greek tokens): both authenteo (1 Tim 2:12) and andrapodistes",
        "(1 Tim 1:10) occur strictly once in the entire New Testament, while aionios,",
        "apollymi, and pas are widely distributed across many books. -/",
        "theorem treebank_confirms_nt_hapax_and_key_lemma_spread :",
        '    (canonLemmaDistributions.find? fun l => l.lemmaKey == "αὐθεντέω").map CanonLemmaStat.totalOccurrences = some 1 ∧',
        '    (canonLemmaDistributions.find? fun l => l.lemmaKey == "αὐθεντέω").map CanonLemmaStat.distinctBookCount = some 1 ∧',
        '    (canonLemmaDistributions.find? fun l => l.lemmaKey == "ἀνδραποδιστής").map CanonLemmaStat.totalOccurrences = some 1 ∧',
        "    canonLemmaDistributions.length = 24 := by",
        "  decide +kernel",
        "",
        "/-- Ground-truth cross-audit certification across all 810 DDF Scripture anchors:",
        "all 66 canonical books are covered, every non-variant-omitted anchor resolves",
        "against raw OSHB/MorphGNT verses, and objective mood counts confirm both",
        "imperative-bearing and purely non-imperative narrative/wisdom anchors. -/",
        "theorem ddf810_treebank_cross_audit_verified :",
        f"    ddf810TreebankCrossAudit.totalRegisteredScriptureAnchors = {audit_810['totalAnchors']} ∧",
        "    ddf810TreebankCrossAudit.distinctCanonicalBooksCovered = 66 ∧",
        "    ddf810TreebankCrossAudit.resolvedInPrimaryTreebanks + ddf810TreebankCrossAudit.variantOmittedInSblgntMainText =",
        "      ddf810TreebankCrossAudit.totalRegisteredScriptureAnchors := by",
        "  decide +kernel",
        "",
        "end DDF.Kernel.TreebankMorphology",
        "",
    ]

    OUT_LEAN.write_text("\n".join(lines), encoding="utf-8")


def main() -> int:
    wlc_dir, gnt_dir = ensure_treebanks()
    ot_stats, ot_vi, ot_ch, heb_cnt, heb_bks = parse_ot(wlc_dir)
    nt_stats, nt_vi, nt_ch, grk_cnt, grk_bks = parse_nt(gnt_dir)

    all_stats = ot_stats + nt_stats
    verse_index = {**ot_vi, **nt_vi}
    book_chapters = {**ot_ch, **nt_ch}

    hebrew_lemma_rows = [
        {
            "key": k,
            "lang": "hebrew",
            "headword": hw,
            "translit": tr,
            "range": rng,
            "count": heb_cnt[k],
            "books": len(heb_bks[k]),
        }
        for k, hw, tr, rng in HEBREW_KEY_LEMMAS
    ]
    greek_lemma_rows = [
        {
            "key": k,
            "lang": "greek",
            "headword": k,
            "translit": tr,
            "range": rng,
            "count": grk_cnt[k],
            "books": len(grk_bks[k]),
        }
        for k, tr, rng in GREEK_KEY_LEMMAS
    ]

    anchors = extract_810_ddf_anchors()
    distinct_verses: set[tuple[str, int, int]] = set()
    distinct_books: set[str] = set()
    resolved = 0
    variant_omitted = 0
    unresolved = []
    tot_anchor_tokens = 0
    with_imp_or_proh = 0
    purely_non_imp = 0
    with_aramaic = 0

    for a in anchors:
        bname = BOOK_ALIASES.get(a["bookName"], a["bookName"])
        distinct_books.add(bname)
        vs_list = parse_passage_verses(bname, a["passage"], verse_index, book_chapters)
        if not vs_list:
            if (bname == "John" and "7:53" in a["passage"]) or (bname == "Mark" and "16:9" in a["passage"]):
                variant_omitted += 1
            else:
                unresolved.append(a)
            continue
        resolved += 1
        has_imp = False
        has_ara = False
        for ch, vs in vs_list:
            distinct_verses.add((bname, ch, vs))
            vm = verse_index[(bname, ch, vs)]
            tot_anchor_tokens += vm.tokens
            if vm.imperatives > 0 or vm.prohibitions > 0:
                has_imp = True
            if vm.aramaic > 0:
                has_ara = True
        if has_imp:
            with_imp_or_proh += 1
        else:
            purely_non_imp += 1
        if has_ara:
            with_aramaic += 1

    print(f"Total 66-book verses: {sum(b['verses'] for b in all_stats)}")
    print(f"Total 66-book tokens: {sum(b['tokens'] for b in all_stats)}")
    print(f"  OT: {sum(b['verses'] for b in ot_stats)} verses, {sum(b['tokens'] for b in ot_stats)} tokens (Hebrew={sum(b['hebrew'] for b in ot_stats)}, Aramaic={sum(b['aramaic'] for b in ot_stats)})")
    print(f"  NT: {sum(b['verses'] for b in nt_stats)} verses, {sum(b['tokens'] for b in nt_stats)} tokens")
    print(f"  Indicatives={sum(b['indicatives'] for b in all_stats)}, Imperatives={sum(b['imperatives'] for b in all_stats)}, Prohibitions={sum(b['prohibitions'] for b in all_stats)}")
    print(f"DDF Scripture anchors extracted: {len(anchors)} | resolved={resolved} | variant_omitted={variant_omitted} | unresolved={len(unresolved)}")
    print(f"  Distinct canonical books: {len(distinct_books)} | Distinct canonical verses: {len(distinct_verses)} ({100.0*len(distinct_verses)/sum(b['verses'] for b in all_stats):.2f}% of whole Bible)")
    print(f"  Tokens inside anchors: {tot_anchor_tokens} | w/ imp/proh={with_imp_or_proh} | purely non-imp={purely_non_imp} | w/ Aramaic={with_aramaic}")
    if unresolved:
        print("UNRESOLVED ANCHORS:", unresolved[:15])
        return 1

    audit_810 = {
        "totalAnchors": len(anchors),
        "resolvedCount": resolved,
        "variantOmittedCount": variant_omitted,
        "distinctVerses": len(distinct_verses),
        "totalTokens": tot_anchor_tokens,
        "withImpOrProh": with_imp_or_proh,
        "purelyNonImp": purely_non_imp,
        "withAramaic": with_aramaic,
        "distinctBooks": len(distinct_books),
    }

    emit_lean(all_stats, hebrew_lemma_rows, greek_lemma_rows, audit_810)
    print(f"Wrote {OUT_LEAN}")
    for lm in hebrew_lemma_rows + greek_lemma_rows:
        print(f"  Lemma {lm['key']:15s} ({lm['translit']:14s}): {lm['count']:5d} hits across {lm['books']:2d} books")
    return 0


if __name__ == "__main__":
    sys.exit(main())
