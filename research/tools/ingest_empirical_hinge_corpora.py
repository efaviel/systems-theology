"""Recompute the three corpus tables from the local cache. No network or writes.

A rate counts distinct shared n-grams divided by the smaller type inventory.
Keep raw counts for comparisons and reduce only arithmetic summaries. Windows
may cross verse boundaries within a book. Pool books by union of inventories.
Content bigrams use the same explicit Greek stoplist on both sides. Remove the
listed lemmas before taking adjacent pairs. Broad genre groupings include Acts
with Luke and the three letters with John. They are comparison strata.

The control pools Wisdom, Sirach, Tobit BA and Judith. For A:B the background
is the average of A:control and B:control. Subtract it without truncation.
Means give each of the ten unordered NT pairs equal weight. Content-bigram
mean is the unadjusted NT rate. Divisions use exact integer arithmetic.
"""

import argparse
import re
import unicodedata
import xml.etree.ElementTree as ET
from collections import Counter
from fractions import Fraction
from functools import lru_cache
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1]
CACHE = ROOT / ".treebank_cache"
TABLE = ROOT / "formal/ddf-lean/DDF/Sources/EmpiricalHingeCalibrationTables.lean"
INTRA = "SRC.EMPH.SBLGNT.INTRA_STREAM_OVERLAP"
CROSS = "SRC.EMPH.SBLGNT.CROSS_STREAM_OVERLAP"
LEXICAL = "SRC.EMPH.LXX_MT.DIVINE_PREDICATES"
STREAMS = {
    "synoptic": "Mt Mk Lk Ac".split(),
    "johannine": "Jn 1Jn 2Jn 3Jn".split(),
    "pauline": "Ro 1Co 2Co Ga Eph Php Col 1Th 2Th 1Ti 2Ti Tit Phm".split(),
    "hebrews_catholic": "Heb Jas 1Pe 2Pe Jud".split(),
    "revelation": ["Re"],
}
BOOK_PAIRS = (
    ("Mk", "Mt"), ("Mk", "Lk"), ("Mt", "Lk"), ("Jn", "1Jn"),
    ("Eph", "Col"), ("Ro", "Ga"), ("Ro", "1Co"), ("Php", "Col"),
)
CONTROL = ("Wis", "Sir", "TobBA", "Jdt")
METRICS = ("content_2gram", "lemma_3gram", "4gram", "5gram")
CROSS_METRICS = ("4gram", "5gram", "content_2gram")
RATE_UNIT = "shared types / smaller type inventory"
EXCESS_UNIT = "signed difference in overlap proportions"


@lru_cache(maxsize=None)
def greek(lemma):
    """Unify case, final sigma, oxia/tonos and grave/acute accent variants."""
    decomposed = unicodedata.normalize("NFD", lemma.casefold())
    return unicodedata.normalize("NFC", decomposed.replace("\u0300", "\u0301"))


STOP = frozenset(map(greek, """
ὁ καί δέ τε ἀλλά ἤ γάρ οὖν μέν οὐδέ μηδέ οὔτε μήτε ὅτι διότι ὡς ὥστε
ἵνα εἰ ἐάν ἄν οὐ μή ἐν εἰς ἐκ ἐπί ἀπό πρός διά κατά μετά περί παρά
ὑπέρ ὑπό σύν πρό ἀντί ἀνά ἐγώ σύ αὐτός ἑαυτοῦ ἐμός σός οὗτος ἐκεῖνος
ὅς ὅστις τίς τις μου μοῦ μοι με σοῦ σου σοι σε ἡμεῖς ὑμεῖς εἰμί
""".split()))


def read_nt():
    books = {}
    for path in sorted((CACHE / "sblgnt/sblgnt-master").glob("*.txt")):
        book = path.name.split("-")[1]
        assert book not in books, path
        words = []
        for row in path.read_text(encoding="utf-8").splitlines():
            columns = row.split()
            assert len(columns) == 7 and columns[0].isdigit(), (path, row)
            words.append(greek(columns[6]))
        books[book] = words
    partition = [b for group in STREAMS.values() for b in group]
    assert len(partition) == len(set(partition)) == len(books) == 27
    assert set(partition) == set(books)
    assert sum(map(len, books.values())) == 137554, "MorphGNT v6.12 word rows"
    return books


def tf_rows(feature):
    path = CACHE / "lxx_rahlfs/LXX-main/tf/1935" / (feature + ".tf")
    header, data = path.read_text(encoding="utf-8").split("\n\n", 1)
    assert header.splitlines()[0] == ("@edge" if feature == "oslots" else "@node")
    return data.splitlines()


def read_lxx():
    """In this TF release lexemes are dense and the book nodes follow word slots."""
    lemmas = list(map(greek, tf_rows("lex_utf8")))
    labels = tf_rows("book")
    edges = tf_rows("oslots")
    total = len(lemmas)
    assert total == 623693 and len(labels) == total + 57
    books = {}
    previous_end = 0
    for index, book in enumerate(labels[total:]):
        edge = edges[index]
        if index == 0:
            node, edge = edge.split("\t")
            assert int(node) == total + 1
        start, end = map(int, edge.split("-"))
        assert start == previous_end + 1 and start <= end <= total
        assert book not in books and all(b == book for b in labels[start - 1:end])
        books[book] = lemmas[start - 1:end]
        previous_end = end
    assert previous_end == total and sum(len(books[b]) for b in CONTROL) == 40278
    return books


def inventories(words):
    content = [w for w in words if w not in STOP]

    def grams(seq, size):
        return set(zip(*(seq[offset:] for offset in range(size))))

    return dict(zip(METRICS, (grams(content, 2), grams(words, 3),
                              grams(words, 4), grams(words, 5))))


def pool(books, members):
    return {m: set().union(*(books[b][m] for b in members)) for m in CROSS_METRICS}


def overlap(left, right):
    shared = len(left & right)
    size = min(len(left), len(right))
    assert size > 0 and 0 <= shared <= size
    return shared, size


def whole(values, key, count, unit):
    assert isinstance(count, int) and count >= 0 and key not in values
    values[key] = (count, 1, unit)


def summary(values, key, fraction, unit):
    assert key not in values
    values[key] = (fraction.numerator, fraction.denominator, unit)


def overlaps(nt, lxx):
    books = {b: inventories(words) for b, words in nt.items()}
    intra = {}
    whole(intra, "nt_books", len(nt), "MorphGNT books")
    whole(intra, "nt_tokens", sum(map(len, nt.values())), "MorphGNT word rows")
    for a, b in BOOK_PAIRS:
        for m in METRICS:
            intra[f"nt_intra_{a.lower()}_{b.lower()}_{m}"] = (
                *overlap(books[a][m], books[b][m]), RATE_UNIT)

    cross = {}
    control_books = {b: inventories(lxx[b]) for b in CONTROL}
    control = pool(control_books, CONTROL)
    whole(cross, "lxx_control_tokens", sum(len(lxx[b]) for b in CONTROL), "word slots")
    streams = {s: pool(books, members) for s, members in STREAMS.items()}
    null = {}
    for stream, grams in streams.items():
        for m in CROSS_METRICS:
            n, d = overlap(grams[m], control[m])
            cross[f"nt_control_{stream}_{m}"] = (n, d, RATE_UNIT)
            null[stream, m] = Fraction(n, d)

    rates = {m: {} for m in CROSS_METRICS}
    excess = {m: [] for m in ("4gram", "5gram")}
    for a, b in combinations(streams, 2):
        for m in CROSS_METRICS:
            n, d = overlap(streams[a][m], streams[b][m])
            key = f"nt_cross_{a}_{b}_{m}"
            cross[key] = (n, d, RATE_UNIT)
            rate = Fraction(n, d)
            rates[m][a, b] = rate
            if m in excess:
                difference = rate - (null[a, m] + null[b, m]) / 2
                assert -1 <= difference <= 1
                excess[m].append(difference)
                summary(cross, key + "_excess", difference, EXCESS_UNIT)

    for m, differences in excess.items():
        assert len(differences) == 10
        mean = sum(differences) / 10
        assert mean == sum(rates[m].values()) / 10 - sum(null[s, m] for s in streams) / 5
        summary(cross, f"nt_cross_{m}_excess_mean", mean, EXCESS_UNIT)
    summary(cross, "nt_cross_content_2gram_mean", sum(rates["content_2gram"].values()) / 10,
            "mean of ten raw overlap proportions")
    for extreme, a, b, key in (
        (min, "johannine", "hebrews_catholic", "nt_cross_4gram_min_john_heb"),
        (max, "synoptic", "johannine", "nt_cross_4gram_max_syn_john"),
    ):
        assert rates["4gram"][a, b] == extreme(rates["4gram"].values())
        cross[key] = cross[f"nt_cross_{a}_{b}_4gram"]
    cross["nt_cross_col_heb_5gram"] = (*overlap(books["Col"]["5gram"], books["Heb"]["5gram"]),
                                       RATE_UNIT)
    return intra, cross


def lxx_predicates(books):
    names = {
        "latreuo": "λατρεύω", "proskuneo": "προσκυνέω", "epikaleo": "ἐπικαλέω",
        "ktizo": "κτίζω", "thronos": "θρόνος", "soter": "σωτήρ",
    }
    lookup = {greek(lemma): name for name, lemma in names.items()}
    divine = {greek("κύριος"), greek("θεός")}
    angel, name_lemma = greek("ἄγγελος"), greek("ὄνομα")
    counts = Counter()
    for words in books.values():
        for index, word in enumerate(words):
            key = lookup.get(word)
            if key is None:
                continue
            counts[key] += 1
            if key in ("latreuo", "proskuneo", "epikaleo"):
                window = words[max(0, index - 6):index + 7]
                if key in ("latreuo", "proskuneo"):
                    counts[key + "_aggelos"] += angel in window
                if key == "latreuo":
                    counts["latreuo_kyrios_theos"] += not divine.isdisjoint(window)
                if key == "epikaleo":
                    counts["epikaleo_onoma_kyrios_theos"] += (
                        name_lemma in window and not divine.isdisjoint(window))
    expected = {"latreuo": 109, "latreuo_kyrios_theos": 87, "latreuo_aggelos": 0,
                "proskuneo": 227, "proskuneo_aggelos": 5, "epikaleo": 189,
                "epikaleo_onoma_kyrios_theos": 44, "ktizo": 68, "thronos": 165, "soter": 41}
    assert dict(counts) == expected, counts
    values = {}
    whole(values, "lxx_books", len(books), "TF book nodes")
    whole(values, "lxx_tokens", sum(map(len, books.values())), "TF word slots")
    for key in expected:
        whole(values, "lxx_" + key, counts[key], "focal lemma tokens")
    return values


def mt_predicates():
    directory = CACHE / "morphhb/morphhb-master/wlc"
    paths = sorted(path for path in directory.glob("*.xml") if path.stem != "VerseMap")
    expected = {"3068": 6521, "430": 2600, "4397": 213, "5647": 289, "7812": 175}
    stems = Counter()
    counts = Counter()
    total = 0
    ns = "{http://www.bibletechnologies.net/2003/OSIS/namespace}"
    for path in paths:
        book = ET.parse(path).find(f".//{ns}div[@type='book']")
        assert book is not None and book.get("osisID") == path.stem, path
        for word in book.iter(ns + "w"):
            total += 1
            components = word.get("lemma", "").split("/")
            strong = {part.split()[0] for part in components if part.strip()}
            counts.update(strong.intersection(expected))
            if "1254" in strong:
                lexeme, = (c for c in components if c.startswith("1254"))
                morphology = word.attrib["morph"].removeprefix("H").split("/")
                verb, = (tag[1] for tag in morphology if tag.startswith("V"))
                stems[lexeme, verb] += 1
    assert len(paths) == 39 and total == 306785
    assert dict(counts) == expected, counts
    assert stems == {("1254 a", "q"): 38, ("1254 a", "N"): 10,
                     ("1254 a", "p"): 5, ("1254 b", "h"): 1}, stems
    values = {}
    whole(values, "mt_books", len(paths), "OSIS books")
    whole(values, "mt_tokens", total, "OSIS word elements including variant readings")
    for strong in expected:
        whole(values, "mt_h" + strong, counts[strong], "OSIS word elements")
    for (lexeme, code), count in sorted(stems.items()):
        stem = {"q": "qal", "N": "niphal", "p": "piel", "h": "hiphil"}[code]
        whole(values, f"mt_h1254{lexeme[-1]}_{stem}", count, "stem-coded word elements")
    whole(values, "mt_h1254_creation", stems["1254 a", "q"] + stems["1254 a", "N"],
          "Qal and Niphal word elements")
    return values


def check_table(tables, text):
    """Accept only literal exactBound rows in the three empirical records."""
    sources = text.split("def empiricalHingeCalibrationSources : List SourceRecord :=", 1)[1]
    sources = sources.split("def empiricalHingeCalibrationReadings", 1)[0]
    row = re.compile(r'\s*exactBound\s+"(\w+)"\s+\((-?\d+)\s*/\s*(\d+)\)\s+"([^"]+)"\s*')
    for source, expected in tables.items():
        marker = '{ id := "' + source + '"'
        if sources.count(marker) != 1:
            raise ValueError(f"expected exactly one record for {source}")
        block = sources.split(marker)[1].split('{ id := "', 1)[0]
        match = re.search(r'quantitativeBounds\s*:=\s*\[([^\]]*)\]\s*}\s*}', block)
        if not match:
            raise ValueError(f"missing literal bound list in {source}")
        actual = {}
        for entry in match[1].split(","):
            item = row.fullmatch(entry)
            if not item:
                raise ValueError(f"unexpected bound in {source}: {entry.strip()}")
            key, n, d, unit = item.groups()
            if key in actual:
                raise ValueError(f"duplicate {source} {key}")
            actual[key] = (int(n), int(d), unit)
        if actual != expected:
            for key in sorted(actual.keys() | expected.keys()):
                if actual.get(key) != expected.get(key):
                    raise ValueError(f"{source} {key}: stored {actual.get(key)}, "
                                     f"recomputed {expected.get(key)}")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--check", action="store_true", help="compare all mined Lean bounds")
    args = parser.parse_args()
    if not __debug__:
        parser.error("run with Python assertions enabled")
    nt, lxx = read_nt(), read_lxx()
    intra, cross = overlaps(nt, lxx)
    tables = {INTRA: intra, CROSS: cross, LEXICAL: {**lxx_predicates(lxx), **mt_predicates()}}
    for source, values in tables.items():
        print(source)
        for key, (n, d, unit) in values.items():
            print(f"  {key} = {n}/{d} [{unit}]")
    if args.check:
        check_table(tables, TABLE.read_text(encoding="utf-8"))
        print(f"Verified {sum(map(len, tables.values()))} corpus bounds in {len(tables)} sources.")


if __name__ == "__main__":
    main()
