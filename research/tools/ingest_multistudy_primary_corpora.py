"""Recompute multi-tradition primary ancient-corpus tables from local cache.

Pure offline reproducible analysis across four primary open-access ancient
corpora cached under `.treebank_cache/`:
1. ETCBC Dead Sea Scrolls v2.0.5 (CC BY-NC 4.0, Martin Abegg transcriptions,
   1,001 scrolls, 500,995 word nodes, 1,430,241 sign nodes), separating
   surviving ancient ink from modern editorial reconstructions via `rec.tf`.
2. DT-UCPH Samaritan Pentateuch v7.5.0 (CC BY-NC 4.0, Chester Beatty 751 +
   Garizim 1, 5 Torah books, 114,891 word nodes).
3. Open Apostolic Fathers (CC BY-SA 4.0, 15 early Christian Greek works,
   63,220 normalized tokens), measuring within-Ignatius vs cross-author
   4-gram overlap, the Didache-Barnabas "Two Ways" shared source, and exact
   4-gram overlap against MorphGNT SBLGNT (137,554 tokens).
4. Computational Mark Collation (`comp-tc-mark`, CC BY 4.0, Hyytiainen,
   McCollum & Finney, DSH 41 (2026), 284 ancient witnesses x 148 UBS5
   variation units), computing exact extant-denominator agreement fractions.

Run with `--print` to emit exact rational bounds, or `--check` to verify every
registered rational bound in `DDF/Sources/EmpiricalMultiStudyPools.lean`.
"""

import argparse
import csv
import re
import unicodedata
from collections import Counter
from fractions import Fraction
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".treebank_cache"
TARGET_LEAN = ROOT / "formal/ddf-lean/DDF/Sources/EmpiricalMultiStudyPools.lean"

SRC_DSS = "SRC.EMPM.ETCBC.DSS.QUMRAN_PRIMARY"
SRC_SP = "SRC.EMPM.DTUCPH.SAMARITAN_PENTATEUCH"
SRC_AF = "SRC.EMPM.APOSTOLIC_FATHERS.GREEK_CORPUS"
SRC_MARK = "SRC.EMPM.COMPTC.MARK_284_WITNESSES"


def parse_tf_map(path: Path) -> dict[int, str]:
    """Parse a Text-Fabric `@node` feature file into `{node_id: value}`."""
    res: dict[int, str] = {}
    cur = 1
    in_body = False
    with path.open(encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not in_body:
                if line == "":
                    in_body = True
                continue
            if not line:
                cur += 1
                continue
            if "\t" in line:
                k, v = line.split("\t", 1)
                if "-" in k:
                    a, b = map(int, k.split("-"))
                    for idx in range(a, b + 1):
                        res[idx] = v
                    cur = b + 1
                else:
                    idx = int(k)
                    res[idx] = v
                    cur = idx + 1
            else:
                res[cur] = line
                cur += 1
    return res


def parse_oslots_range(path: Path, lo: int, hi: int) -> dict[int, list[int]]:
    """Parse Text-Fabric `@edge` `oslots.tf` for node IDs in `[lo, hi]`."""
    res: dict[int, list[int]] = {}
    cur = 1
    in_body = False
    with path.open(encoding="utf-8") as f:
        for line in f:
            line = line.rstrip("\n")
            if not in_body:
                if line == "":
                    in_body = True
                continue
            if not line:
                cur += 1
                continue
            if "\t" in line:
                k, v = line.split("\t", 1)
                node = int(k)
                cur = node + 1
            else:
                node = cur
                v = line
                cur += 1
            if lo <= node <= hi:
                signs: list[int] = []
                for part in v.split(","):
                    if "-" in part:
                        a, b = map(int, part.split("-"))
                        signs.extend(range(a, b + 1))
                    else:
                        signs.append(int(part))
                res[node] = signs
    return res


def strip_hebrew_niqqud(s: str) -> str:
    s = unicodedata.normalize("NFKD", s)
    return "".join(ch for ch in s if ("\u05d0" <= ch <= "\u05ea") or ch in "_0123456789")


def norm_greek(tok: str) -> str:
    nfd = unicodedata.normalize("NFD", tok)
    stripped = "".join(ch for ch in nfd if unicodedata.category(ch) != "Mn")
    return re.sub(r"[^α-ωΑ-Ως]", "", stripped).lower().replace("ς", "σ")


def ngrams(toks: list[str], n: int = 4) -> set[tuple[str, ...]]:
    return {tuple(toks[i : i + n]) for i in range(len(toks) - n + 1)}


def compute_dss() -> dict[str, Fraction]:
    d = CACHE / "dss_205"
    otype_ranges: dict[str, tuple[int, int]] = {}
    for ln in (d / "otype.tf").read_text(encoding="utf-8").splitlines():
        if "\t" in ln:
            k, v = ln.split("\t", 1)
            if "-" in k:
                a, b = map(int, k.split("-"))
                otype_ranges[v] = (a, b)
            elif k.isdigit():
                otype_ranges[v] = (int(k), int(k))

    s_lo, s_hi = otype_ranges["scroll"]
    w_lo, w_hi = otype_ranges["word"]
    f_lo, f_hi = otype_ranges["fragment"]

    biblical = parse_tf_map(d / "biblical.tf")
    lex = parse_tf_map(d / "lex.tf")
    rec = parse_tf_map(d / "rec.tf")
    scroll = parse_tf_map(d / "scroll.tf")
    w_slots = parse_oslots_range(d / "oslots.tf", w_lo, w_hi)

    bib_scrolls = sum(1 for i in range(s_lo, s_hi + 1) if biblical.get(i) == "1")
    mixed_scrolls = sum(1 for i in range(s_lo, s_hi + 1) if biblical.get(i) == "2")
    nonbib_scrolls = (s_hi - s_lo + 1) - bib_scrolls - mixed_scrolls

    fully_ext = part_rec = fully_rec = 0
    bib_words = nonbib_words = 0
    words: list[tuple[str, bool, str, bool]] = []
    lex_ext = Counter()

    for w in range(w_lo, w_hi + 1):
        slots = w_slots.get(w, [])
        n_rec = sum(1 for s in slots if s in rec)
        if n_rec == 0:
            fully_ext += 1
        elif n_rec == len(slots):
            fully_rec += 1
        else:
            part_rec += 1
        has_ext = n_rec < len(slots) if slots else False
        is_bib = biblical.get(w) == "1"
        if is_bib:
            bib_words += 1
        else:
            nonbib_words += 1
        lx = lex.get(w, "")
        base = "" if ("#" in lx or not lx) else strip_hebrew_niqqud(lx)
        words.append((scroll.get(w, ""), is_bib, base, has_ext))
        if not is_bib and has_ext and base:
            lex_ext[base] += 1

    divine = {"יהוה", "אלהים", "אל_5"}
    bara_tot = bara_div = bara_ang = 0
    avad_tot = avad_div = avad_ang = 0
    for i, (sc, is_bib, base, has_ext) in enumerate(words):
        if is_bib or not has_ext:
            continue
        if base not in ("ברא_1", "עבד_1"):
            continue
        nbrs = [
            words[j][2]
            for j in range(max(0, i - 6), min(len(words), i + 7))
            if j != i and words[j][0] == sc
        ]
        hd = any(x in divine for x in nbrs)
        ha = any(x == "מלאך" for x in nbrs)
        if base == "ברא_1":
            bara_tot += 1
            if hd:
                bara_div += 1
            if ha:
                bara_ang += 1
        else:
            avad_tot += 1
            if hd:
                avad_div += 1
            if ha:
                avad_ang += 1

    total_words = w_hi - w_lo + 1
    return {
        "dss_total_scrolls": Fraction(s_hi - s_lo + 1, 1),
        "dss_biblical_scrolls": Fraction(bib_scrolls, 1),
        "dss_mixed_scrolls": Fraction(mixed_scrolls, 1),
        "dss_nonbiblical_scrolls": Fraction(nonbib_scrolls, 1),
        "dss_total_fragments": Fraction(f_hi - f_lo + 1, 1),
        "dss_total_words": Fraction(total_words, 1),
        "dss_fully_extant_word_share": Fraction(fully_ext, total_words),
        "dss_partially_reconstructed_word_share": Fraction(part_rec, total_words),
        "dss_fully_reconstructed_word_share": Fraction(fully_rec, total_words),
        "dss_nonbiblical_extant_bara_count": Fraction(bara_tot, 1),
        "dss_nonbiblical_extant_bara_near_divine_6w": Fraction(bara_div, 1),
        "dss_nonbiblical_extant_bara_near_malak_6w": Fraction(bara_ang, 1),
        "dss_nonbiblical_extant_avad_count": Fraction(avad_tot, 1),
        "dss_nonbiblical_extant_avad_near_divine_6w": Fraction(avad_div, 1),
        "dss_nonbiblical_extant_avad_near_malak_6w": Fraction(avad_ang, 1),
        "dss_nonbiblical_extant_malak_count": Fraction(lex_ext["מלאך"], 1),
        "dss_nonbiblical_extant_yhwh_count": Fraction(lex_ext["יהוה"], 1),
        "dss_nonbiblical_extant_el_count": Fraction(lex_ext["אל_5"], 1),
    }


def compute_samaritan() -> dict[str, Fraction]:
    d = CACHE / "sp_750"
    lex = parse_tf_map(d / "lex.tf")
    vs = parse_tf_map(d / "vs.tf")
    cnt = Counter(lex.values())
    bara_qal = sum(1 for i, v in lex.items() if v == "BR>[" and vs.get(i) == "qal")
    bara_nif = sum(1 for i, v in lex.items() if v == "BR>[" and vs.get(i) == "nif")
    return {
        "sp_total_word_nodes": Fraction(len(lex), 1),
        "sp_torah_books_n": Fraction(5, 1),
        "sp_yhwh_count": Fraction(cnt["JHWH/"], 1),
        "sp_elohim_count": Fraction(cnt[">LHJM/"], 1),
        "sp_bara_total_count": Fraction(cnt["BR>["], 1),
        "sp_bara_qal_count": Fraction(bara_qal, 1),
        "sp_bara_niphal_count": Fraction(bara_nif, 1),
        "sp_malak_count": Fraction(cnt["ML>K/"], 1),
    }


def compute_apostolic_fathers() -> dict[str, Fraction]:
    sbl_toks: list[str] = []
    for p in sorted((CACHE / "sblgnt/sblgnt-master").glob("*-morphgnt.txt")):
        for ln in p.read_text(encoding="utf-8").splitlines():
            cols = ln.split()
            if len(cols) >= 4:
                nw = norm_greek(cols[3])
                if nw:
                    sbl_toks.append(nw)
    assert len(sbl_toks) == 137554
    sbl_4g = ngrams(sbl_toks, 4)

    af_dir = CACHE / "apostolic-fathers/texts"
    work_tokens: dict[str, list[str]] = {}
    for p in sorted(af_dir.glob("*.txt")):
        toks: list[str] = []
        for ln in p.read_text(encoding="utf-8").splitlines():
            parts = ln.strip().split(None, 1)
            if len(parts) == 2:
                for w in parts[1].split():
                    nw = norm_greek(w)
                    if nw:
                        toks.append(nw)
        work_tokens[p.stem] = toks

    ign_names = [k for k in sorted(work_tokens) if "ignatius" in k]
    non_ign = [
        "001-i_clement",
        "010-polycarp-philippians",
        "011-didache",
        "012-barnabas",
        "013-shepherd",
        "015-diognetus",
    ]
    ign_all = [t for k in ign_names for t in work_tokens[k]]

    ign_inter = ign_denom = 0
    for i in range(len(ign_names)):
        for j in range(i + 1, len(ign_names)):
            s1, s2 = ngrams(work_tokens[ign_names[i]]), ngrams(work_tokens[ign_names[j]])
            ign_inter += len(s1 & s2)
            ign_denom += min(len(s1), len(s2))

    indep_works = [("ignatius_7", ign_all)] + [(k, work_tokens[k]) for k in non_ign]
    cross_inter = cross_denom = 0
    did_barn_inter = did_barn_denom = 0
    for i in range(len(indep_works)):
        for j in range(i + 1, len(indep_works)):
            n1, t1 = indep_works[i]
            n2, t2 = indep_works[j]
            s1, s2 = ngrams(t1), ngrams(t2)
            inter = len(s1 & s2)
            denom = min(len(s1), len(s2))
            cross_inter += inter
            cross_denom += denom
            if {n1, n2} == {"011-didache", "012-barnabas"}:
                did_barn_inter, did_barn_denom = inter, denom

    af_nt_hit = af_nt_tot = 0
    ign_nt_hit = ign_nt_tot = 0
    poly_nt_hit = poly_nt_tot = 0
    for name, toks in work_tokens.items():
        g4 = ngrams(toks, 4)
        hit = len(g4 & sbl_4g)
        af_nt_hit += hit
        af_nt_tot += len(g4)
        if "ignatius" in name:
            ign_nt_hit += hit
            ign_nt_tot += len(g4)
        if name == "010-polycarp-philippians":
            poly_nt_hit, poly_nt_tot = hit, len(g4)

    ign_theos_ic = 0
    for name in ign_names:
        toks = work_tokens[name]
        for i, t in enumerate(toks):
            if t in ("θεοσ", "θεου", "θεω", "θεον", "θεε"):
                nbr = toks[max(0, i - 4) : min(len(toks), i + 5)]
                if any(x.startswith("ιησου") or x.startswith("χριστ") for x in nbr):
                    ign_theos_ic += 1

    return {
        "af_works_n": Fraction(len(work_tokens), 1),
        "af_total_normalized_tokens": Fraction(sum(len(v) for v in work_tokens.values()), 1),
        "af_within_ignatius_21pairs_4gram_rate": Fraction(ign_inter, ign_denom),
        "af_cross_author_21pairs_4gram_rate": Fraction(cross_inter, cross_denom),
        "af_didache_barnabas_two_ways_4gram_rate": Fraction(did_barn_inter, did_barn_denom),
        "af_cross_author_excl_two_ways_4gram_rate": Fraction(
            cross_inter - did_barn_inter, cross_denom - did_barn_denom
        ),
        "af_all15_vs_sblgnt_4gram_rate": Fraction(af_nt_hit, af_nt_tot),
        "af_ignatius7_vs_sblgnt_4gram_rate": Fraction(ign_nt_hit, ign_nt_tot),
        "af_polycarp_vs_sblgnt_4gram_rate": Fraction(poly_nt_hit, poly_nt_tot),
        "af_ignatius7_theos_near_iesous_christos_4w": Fraction(ign_theos_ic, 1),
    }


def compute_comp_tc_mark() -> dict[str, Fraction]:
    with (CACHE / "comp-tc-mark/csv/ecm_mark_readings_matrix.csv").open(
        encoding="utf-8-sig"
    ) as f:
        rows = list(csv.reader(f))
    units = len(rows[0]) - 1
    witnesses = {r[0]: r[1:] for r in rows[1:]}

    def agree(w1: str, w2: str) -> Fraction:
        same = comp = 0
        for a, b in zip(witnesses[w1], witnesses[w2]):
            a, b = a.strip(), b.strip()
            if a and b and a != "NA" and b != "NA" and a != "?" and b != "?":
                comp += 1
                if a == b:
                    same += 1
        return Fraction(same, comp)

    ext100: list[Fraction] = []
    for w in witnesses:
        if w == "A":
            continue
        same = comp = 0
        for a, b in zip(witnesses[w], witnesses["A"]):
            a, b = a.strip(), b.strip()
            if a and b and a != "NA" and b != "NA" and a != "?" and b != "?":
                comp += 1
                if a == b:
                    same += 1
        if comp >= 100:
            ext100.append(Fraction(same, comp))
    ext100.sort()
    median_ext100 = ext100[len(ext100) // 2]

    return {
        "mark_collation_witnesses_n": Fraction(len(witnesses), 1),
        "mark_ubs5_variation_units_n": Fraction(units, 1),
        "mark_extant_ge100_witnesses_n": Fraction(len(ext100), 1),
        "mark_03_vaticanus_vs_ausgangstext_ubs5": agree("03", "A"),
        "mark_01_sinaiticus_vs_ausgangstext_ubs5": agree("01", "A"),
        "mark_01_vs_03_ubs5_agreement": agree("01", "03"),
        "mark_majority_text_vs_ausgangstext_ubs5": agree("MT", "A"),
        "mark_02_alexandrinus_vs_ausgangstext_ubs5": agree("02", "A"),
        "mark_05_bezae_vs_ausgangstext_ubs5": agree("05", "A"),
        "mark_p45_vs_ausgangstext_ubs5_extant19": agree("P45", "A"),
        "mark_p45_vs_majority_text_ubs5_extant18": agree("P45", "MT"),
        "mark_extant_ge100_median_vs_ausgangstext": median_ext100,
    }


def all_tables() -> dict[str, dict[str, Fraction]]:
    return {
        SRC_DSS: compute_dss(),
        SRC_SP: compute_samaritan(),
        SRC_AF: compute_apostolic_fathers(),
        SRC_MARK: compute_comp_tc_mark(),
    }


def parse_lean_point_bounds(text: str) -> dict[tuple[str, str], Fraction]:
    """Extract `(source_id, bound_label) -> exact point Fraction` from Lean table."""
    found: dict[tuple[str, str], Fraction] = {}
    cur_src: str | None = None
    cur_lbl: str | None = None
    for ln in text.splitlines():
        m_src = re.search(r'id\s*:=\s*"([^"]+)"', ln)
        if m_src:
            cur_src = m_src.group(1)
            cur_lbl = None
            continue
        m_lbl = re.search(r'\(\s*"([^"]+)"\s*,', ln)
        if m_lbl and cur_src:
            cur_lbl = m_lbl.group(1)
        m_pt = re.search(r"point\s*:=\s*some\s*\(?\s*(-?\d+)\s*(?:/\s*(\d+))?\s*\)?", ln)
        if m_pt and cur_src and cur_lbl:
            num = int(m_pt.group(1))
            den = int(m_pt.group(2)) if m_pt.group(2) else 1
            found[(cur_src, cur_lbl)] = Fraction(num, den)
            cur_lbl = None
    return found


def main() -> None:
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--print", action="store_true", help="Print computed rational tables")
    parser.add_argument("--check", action="store_true", help="Verify bounds in EmpiricalMultiStudyPools.lean")
    args = parser.parse_args()

    tables = all_tables()
    if args.print or not args.check:
        total = 0
        for src_id, bounds in tables.items():
            print(f"=== {src_id} ({len(bounds)} bounds) ===")
            for lbl, val in bounds.items():
                total += 1
                if val.denominator == 1:
                    print(f"  {lbl}: {val.numerator}")
                else:
                    print(f"  {lbl}: {val.numerator} / {val.denominator} ({float(val):.6f})")
        print(f"Total primary corpus bounds: {total} across {len(tables)} sources")

    if args.check:
        lean_text = TARGET_LEAN.read_text(encoding="utf-8")
        registered = parse_lean_point_bounds(lean_text)
        checked = 0
        for src_id, bounds in tables.items():
            for lbl, expected in bounds.items():
                key = (src_id, lbl)
                assert key in registered, f"Missing bound in Lean table: {key}"
                actual = registered[key]
                assert actual == expected, f"Mismatch for {key}: Lean={actual} vs corpus={expected}"
                checked += 1
        print(f"Verified {checked} multi-study primary corpus bounds across {len(tables)} sources.")


if __name__ == "__main__":
    main()
