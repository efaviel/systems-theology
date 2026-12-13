"""Verse-level, ordered lexical and morphosyntactic concordance. Standard library only."""
import argparse
import hashlib
import itertools
import json
import math
import re
import unicodedata
from collections import Counter, defaultdict
from pathlib import Path


def norm(x):
    return "".join(c for c in unicodedata.normalize("NFD", x.casefold())
                   if unicodedata.category(c).startswith("L"))


def greek(code):
    # Collapse the second-aorist stem distinction, retain tense/voice/mood/person/number.
    return re.sub("^V2A", "VA", code.replace("-", "").replace(".", ""))


def macula(folder, lang):
    files = sorted((folder / lang).glob("*.tlr"))
    if not files:
        raise ValueError(f"No {lang} rows")
    for p in files:
        rows = defaultdict(dict)
        with p.open(encoding="utf8") as f:
            for line in f:
                if "\tw\t" not in line:
                    continue
                fields = line.rstrip("\r\n").split("\t")
                d = dict(x.split("=", 1) for x in fields[3:]
                         if x.startswith(("ref=", "id=", "lemma=", "morph=")))
                ref = d["ref"].split("!")[0]
                code = d.get("morph", "")
                token = (norm(d.get("lemma", "")), norm(fields[2]), greek(code) if lang == "grc" else code)
                i = d["id"]
                if i in rows[ref] and rows[ref][i] != token:
                    raise ValueError(f"Conflicting token {i}")
                rows[ref][i] = token
        for ref, tokens in rows.items():
            yield ref, [t for _, t in sorted(tokens.items())]


def tf_words(folder):
    def column(name):
        with (folder / (name + ".tf")).open(encoding="utf8") as f:
            for line in f:
                if not line.strip():
                    break
            for line in f:
                value = line.rstrip("\n")
                if "\t" in value:
                    raise ValueError("Expected a dense word feature in " + name)
                yield value
    cols = map(column, ("word", "book", "chapter", "verse", "lex_utf8", "morphology"))
    expected = next(x for x in (folder / "otype.tf").read_text(encoding="utf8").splitlines()
                    if x.endswith("\tword"))
    size = int(expected.split("\t")[0].split("-")[1])
    count = 0
    for word, book, ch, v, lemma, code in zip(*cols):
        count += 1
        yield f"{book} {ch}:{v}", (norm(lemma), norm(word), greek(code))
    if count != size:
        raise ValueError(f"Incomplete TF words {count}/{size}")


def lxx(folder):
    for ref, items in itertools.groupby(tf_words(folder), lambda x: x[0]):
        yield ref, [item[1] for item in items]


def measure(stream, query, samples):
    slots = [{norm(x) for x in slot} for slot in query["slots"]]
    codes = query["morph"]
    phrase = [norm(w) for w in query["phrase"]]
    if not slots or len(slots) != len(codes) or not all(slots) or not phrase:
        raise ValueError("Supply nonempty aligned slots, morph and phrase")
    hits = Counter()
    examples, references = {}, defaultdict(list)
    fingerprint = hashlib.sha256()
    total = words = 0
    for ref, rows in stream:
        total += 1
        words += len(rows)
        fingerprint.update((ref + "\0" + "\n".join("\t".join(t) for t in rows) + "\0").encode())
        lexical = typed = 0
        surface = []
        for lemma, word, code in rows:
            surface.append(word)
            if lexical < len(slots) and lemma in slots[lexical]:
                lexical += 1
            if typed < len(slots) and lemma in slots[typed] and code == codes[typed]:
                typed += 1
        exact = any(w == phrase[0] and surface[i:i + len(phrase)] == phrase for i, w in enumerate(surface))
        tests = dict(pair=lexical >= 2, ordered=lexical == len(slots),
                     morph_ordered=typed == len(slots), contiguous=exact)
        if ref in samples:
            examples[ref] = dict(**tests, matched_slots=lexical, matched_morph_slots=typed)
        for k, match in tests.items():
            if match:
                hits[k] += 1
                references[k].append(ref)
    if not total or set(samples) != examples.keys():
        raise ValueError(f"Missing sample verses {set(samples) - examples.keys()}")
    counts = {k: hits[k] for k in tests}
    return dict(verses=total, words=words, normalized_sha256=fingerprint.hexdigest(),
                counts=counts, information_bits={k: round(math.log2(total/n), 6) if n else None
                                                for k, n in counts.items()},
                matches={k: references[k] for k in counts}, samples=examples)


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    ap.add_argument("--corpus", type=Path, default=Path("corpus"))
    ap.add_argument("--lxx", type=Path, default=Path("../../../.treebank_cache/lxx_rahlfs/LXX-main/tf/1935"))
    ap.add_argument("--query", type=Path, default=Path("overlays/eyes_opened_query.json"))
    ap.add_argument("--out", type=Path, default=Path("out/allusion.json"))
    a = ap.parse_args()
    q = json.loads(a.query.read_text(encoding="utf8"))
    measurements = {}
    for lang, stream in [("lxx", lxx(a.lxx)), ("grc", macula(a.corpus, "grc")), ("hbo", macula(a.corpus, "hbo"))]:
        if lang == "hbo" and "hebrew" not in q:
            continue
        m = measure(stream, q["hebrew" if lang == "hbo" else "greek"], q["samples"].get(lang, []))
        measurements[lang] = m
        print(lang, m["verses"], m["words"], m["counts"], m["matches"]["morph_ordered"][:10])
    if "expectedNT" in q:
        if measurements["grc"]["matches"]["ordered"] != q["expectedNT"]:
            raise ValueError("NT lemma inventory changed")
        for ref, lemmas in q.get("controls", {}).items():
            verse = next(row for key, row in macula(a.corpus, "grc") if key == ref)
            if any(norm(x) not in {t[0] for t in verse} for x in lemmas):
                raise ValueError("Missing contextual anchor at " + ref)
    a.out.parent.mkdir(exist_ok=True, parents=True)
    a.out.write_text(json.dumps(dict(query=q, measurements=measurements), ensure_ascii=False,
                                indent=2) + "\n", encoding="utf8", newline="\n")


if __name__ == "__main__":
    main()
