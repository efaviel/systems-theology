"""Attach the translators' figure-of-speech notes to the corpus rows.

Whether a statement is meant literally is not something grammar decides. "I
am the door" and "I am the shepherd's brother" have the same grammar. This
step takes that judgment from outside: the unfoldingWord Translation Notes,
in the copies that ship inside the MACULA repositories, mark where their
writers saw a metaphor, an idiom, a hyperbole and so on. The marks are
written onto the word rows of the corpus:

    fig=<kind>[+<kind>...]    the note quotes these words of the original
    figg=<kind>[+<kind>...]   the note quotes English only, and the word was
                              found through the word-by-word English glosses
    figv=<kind>[+<kind>...]   a note on this verse whose words could not be
                              found; written once, on the first word of the
                              verse in each sentence

The kinds are the notes' own: metaphor, exmetaphor (a metaphor carried over
several verses), personification, hyperbole, irony, idiom, euphemism,
metonymy, synecdoche, litotes, apostrophe.

The marks never change what a sentence is read as. They are carried on the
reading, and the reasoning step uses them to keep a statement that is not
meant literally apart from the literal ones.

Only these eleven kinds are attached. The notes' other tags (rhetorical
question, past for future, hypothetical, double negative, imperative,
quotation inside quotation) are what `validate.py` scores the reading rules
against, and they are never given to the rules.

The notes follow the verse numbers of English Bibles; the Hebrew rows follow
the Hebrew numbers. Where the two differ (many psalms, and a few chapters
elsewhere) a note is tried against its own verse and the two beside it, and
placed where its words are found best.

Usage:
    python -I pipeline/attach_figures.py --corpus corpus --cache <treebank_cache>
    python -I pipeline/attach_figures.py --corpus corpus --cache <treebank_cache> --evaluate

`--evaluate` changes nothing. It measures how well the English route finds
the words, on the Hebrew notes that quote both the original and English.

Source: unfoldingWord Translation Notes (CC BY-SA 4.0, unfoldingWord), as
filtered for figures of speech in github.com/Clear-Bible/macula-greek and
macula-hebrew under `sources/door43`.
"""
from __future__ import annotations

import argparse
import collections
import csv
import hashlib
import json
import pathlib
import re
import sys
import unicodedata

KINDS = ["metaphor", "exmetaphor", "personification", "hyperbole", "irony", "idiom",
         "euphemism", "metonymy", "synecdoche", "litotes", "apostrophe"]
NOTE_FILES = {
    "grc": "macula-greek/sources/door43/figures-of-speech/UTN-figures-of-speech-NT.tsv",
    "hbo": "macula-hebrew/sources/door43/UTN-figures-of-speech-OT.tsv",
}
ATTRIBUTION = ("unfoldingWord Translation Notes (CC BY-SA 4.0, unfoldingWord), as filtered for "
               "figures of speech in the MACULA repositories under sources/door43")
HELD_OUT_ONE_IN = 5
CONTENT = {"noun", "verb", "adj", "adv", "num"}
STOP = set("""a an the of to in on at by for from with and or but not no nor so as is are was were be been
being am do does did has have had will would shall should may might can could that this these those
it its he him his she her hers they them their theirs you your yours we us our ours i me my mine who
whom whose which what there here then than when while if into unto upon out up down over under all
o oh let also even very""".split())
# how much of an English quotation must be found for a word to count
MIN_SHARE = 0.5


def held_out(verse: str) -> bool:
    return int(hashlib.sha256(verse.encode("utf-8")).hexdigest(), 16) % HELD_OUT_ONE_IN == 0


def norm_greek(s: str) -> str:
    s = unicodedata.normalize("NFD", s.lower())
    s = "".join(ch for ch in s if unicodedata.category(ch) != "Mn").replace("ς", "σ")
    return "".join(ch for ch in s if ch.isalpha())


def norm_hebrew(s: str) -> str:
    return "".join(ch for ch in s if "א" <= ch <= "ת")


def stem(word: str) -> str:
    w = word.lower()
    for suffix in ("ing", "ed", "es", "s"):
        if len(w) > len(suffix) + 2 and w.endswith(suffix):
            return w[: -len(suffix)]
    return w


def english_tokens(s: str) -> list[str]:
    return [stem(w) for w in re.findall(r"[A-Za-z]+", s.replace("’", "'")) if w.lower() not in STOP]


def load_notes(path: pathlib.Path):
    """verse -> list of (kind, original quote, occurrence, English quote)."""
    notes: dict[str, list] = collections.defaultdict(list)
    csv.field_size_limit(10 ** 9)
    with path.open(encoding="utf-8", newline="") as fh:
        rd = csv.reader(fh, delimiter="\t", quoting=csv.QUOTE_NONE)
        head = next(rd)
        for row in rd:
            d = dict(zip(head, row))
            tag = d.get("SupportReference", "").strip()
            kind = tag[5:] if tag.startswith("figs-") else ""
            if kind not in KINDS:
                continue
            try:
                occ = int(float(d.get("Occurrence", "1") or "1"))
            except ValueError:
                occ = 1
            notes[d.get("VerseId", "").strip()].append(
                (kind, d.get("OrigQuote", "").strip(), occ, d.get("GLQuote", "").strip()))
    return notes


class Unit:
    """One word of a verse: a Greek word, or a Hebrew word with all its parts."""
    __slots__ = ("lines", "form", "gloss", "content")

    def __init__(self):
        self.lines: list[int] = []
        self.form = ""
        self.gloss: list[str] = []
        self.content = False


def find_original(units: list[Unit], quote: str, occurrence: int, norm) -> tuple[set[int], str]:
    """Positions of the verse's words that the quotation covers, and how they
    were found: 'exact' (every stretch in a row), 'loose' (in order with
    gaps), or '' (not found)."""
    forms = [u.form for u in units]
    segments = [[norm(t) for t in re.split(r"[\s־]+", seg) if norm(t)]
                for seg in re.split(r"…|&|\.\.\.", quote)]
    segments = [s for s in segments if s]
    if not segments:
        return set(), ""
    hit: set[int] = set()
    start = 0
    exact = True
    for k, seg in enumerate(segments):
        places = [i for i in range(start, len(forms) - len(seg) + 1) if forms[i:i + len(seg)] == seg]
        if not places:
            exact = False
            break
        want = occurrence if (k == 0 and occurrence > 1) else 1
        i = places[min(want, len(places)) - 1]
        hit.update(range(i, i + len(seg)))
        start = i + len(seg)
    if exact:
        return hit, "exact"
    tokens = [t for seg in segments for t in seg]
    hit, pos = set(), 0
    for t in tokens:
        j = next((i for i in range(pos, len(forms)) if forms[i] == t), None)
        if j is not None:
            hit.add(j)
            pos = j + 1
    if tokens and len(hit) / len(tokens) >= 0.7:
        return hit, "loose"
    return set(), ""


def find_english(units: list[Unit], quote: str) -> tuple[set[int], float]:
    """The stretch of the verse that the English quotation renders, found
    through the word-by-word English glosses, and the share of the
    quotation's words that the stretch accounts for.

    A word counts when all its glosses stand in the quotation. A quotation is
    one stretch of the verse, so of all stretches no longer than twice the
    quotation the one is taken that accounts for most of its words, the
    shortest such; every content word from its first to its last counted
    word is marked."""
    want = english_tokens(quote)
    if not want:
        return set(), 0.0
    wanted = set(want)
    counted = [u.content and bool(u.gloss) and all(g in wanted for g in u.gloss) for u in units]
    span = max(3, 2 * len(wanted))
    best: tuple[int, int, int, int] | None = None  # covered, -length, first, last
    for a in range(len(units)):
        if not counted[a]:
            continue
        covered: set[str] = set()
        for b in range(a, min(len(units), a + span)):
            if not counted[b]:
                continue
            covered.update(units[b].gloss)
            cand = (len(covered), -(b - a + 1), a, b)
            if best is None or cand[:2] > best[:2]:
                best = cand
    if best is None:
        return set(), 0.0
    _, _, a, b = best
    return {i for i in range(a, b + 1) if units[i].content}, best[0] / len(wanted)


def read_book(path: pathlib.Path, lang: str):
    """Lines of a corpus file, and for each verse its words in text order."""
    lines = path.read_text(encoding="utf-8").split("\n")
    norm = norm_greek if lang == "grc" else norm_hebrew
    verses: dict[str, dict[str, Unit]] = collections.defaultdict(dict)
    sentence_of: dict[int, int] = {}
    order: dict[str, list] = collections.defaultdict(list)
    sentence = -1
    for n, line in enumerate(lines):
        cols = line.split("\t")
        if len(cols) >= 2 and cols[1] == "s":
            sentence += 1
            continue
        if len(cols) < 3 or cols[1] != "w":
            continue
        cols = [c for c in cols if not (c.startswith("fig=") or c.startswith("figg=")
                                        or c.startswith("figv="))]
        lines[n] = "\t".join(cols)
        at = dict(c.split("=", 1) for c in cols[3:] if "=" in c)
        ref = at.get("ref", "")
        if "!" not in ref:
            continue
        verse, word = ref.split("!", 1)
        sentence_of[n] = sentence
        u = verses[verse].setdefault(word, Unit())
        u.lines.append(n)
        order[verse].append((at.get("id", ""), word, n, cols[2], at))
    for verse, rows in order.items():
        for _, word, _, text, at in sorted(rows, key=lambda r: r[0]):
            u = verses[verse][word]
            u.form += norm(text)
            if at.get("class") in CONTENT:
                u.content = True
                u.gloss += english_tokens(at.get("english", "") or at.get("gloss", "").replace(".", " "))
    ordered = {}
    for verse, rows in order.items():
        seen, seq = set(), []
        for _, word, _, _, _ in sorted(rows, key=lambda r: r[0]):
            if word not in seen:
                seen.add(word)
                seq.append(verses[verse][word])
        ordered[verse] = seq
    return lines, ordered, sentence_of


def neighbours(verse: str) -> list[str]:
    """The verse, then the one after and the one before in its chapter."""
    m = re.match(r"^(.+):(\d+)$", verse)
    if not m:
        return [verse]
    head, v = m.group(1), int(m.group(2))
    return [verse, f"{head}:{v + 1}"] + ([f"{head}:{v - 1}"] if v > 1 else [])


def place(note, verse: str, ordered, lang: str, use_english: bool):
    """Where a note's words stand: (verse, positions, route) with route
    'exact', 'loose', 'english' or '' when they were not found."""
    kind, orig, occ, gl = note
    norm = norm_greek if lang == "grc" else norm_hebrew
    tries = neighbours(verse) if lang == "hbo" else [verse]
    if orig:
        for v in tries:
            hit, how = find_original(ordered.get(v, []), orig, occ, norm)
            if how == "exact":
                return v, hit, how
        for v in tries:
            hit, how = find_original(ordered.get(v, []), orig, occ, norm)
            if how:
                return v, hit, how
        return verse, set(), ""
    if gl and use_english:
        best = (verse, set(), 0.0)
        for v in tries:
            hit, share = find_english(ordered.get(v, []), gl)
            if share > best[2]:
                best = (v, hit, share)
        if best[1] and best[2] >= MIN_SHARE:
            return best[0], best[1], "english"
    return verse, set(), ""


def annotate(path: pathlib.Path, lang: str, notes, stats, use_english: bool) -> str:
    lines, ordered, sentence_of = read_book(path, lang)
    located: dict[int, tuple[set, set]] = collections.defaultdict(lambda: (set(), set()))
    loose_kinds: dict[str, set] = collections.defaultdict(set)
    for verse in list(ordered):
        for note in notes.get(verse, []):
            stats["notes"] += 1
            v, hit, how = place(note, verse, ordered, lang, use_english)
            if not how:
                stats["not_found"] += 1
                loose_kinds[verse].add(note[0])
                continue
            stats[how] += 1
            if v != verse:
                stats["moved_verse"] += 1
            for i in hit:
                for n in ordered[v][i].lines:
                    located[n][1 if how == "english" else 0].add(note[0])
    first_in: dict[tuple[str, int], int] = {}
    for verse, seq in ordered.items():
        for u in seq:
            for n in u.lines:
                key = (verse, sentence_of[n])
                if key not in first_in or n < first_in[key]:
                    first_in[key] = n
    extra: dict[int, list[str]] = collections.defaultdict(list)
    for n, (by_quote, by_gloss) in located.items():
        if by_quote:
            extra[n].append("fig=" + "+".join(k for k in KINDS if k in by_quote))
        only_gloss = by_gloss - by_quote
        if only_gloss:
            extra[n].append("figg=" + "+".join(k for k in KINDS if k in only_gloss))
        stats["words_marked"] += 1
    for (verse, _), n in first_in.items():
        if loose_kinds.get(verse):
            extra[n].append("figv=" + "+".join(k for k in KINDS if k in loose_kinds[verse]))
    for n, add in extra.items():
        lines[n] = lines[n] + "\t" + "\t".join(add)
    text = "\n".join(lines)
    path.write_text(text, encoding="utf-8", newline="\n")
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def evaluate(corpus: pathlib.Path, notes) -> None:
    """How well the English route finds the words the notes quote in Hebrew,
    on the notes that give both."""
    tally = {False: collections.Counter(), True: collections.Counter()}
    for path in sorted((corpus / "hbo").glob("*.tlr")):
        _, ordered, _ = read_book(path, "hbo")
        for verse in ordered:
            for note in notes.get(verse, []):
                kind, orig, occ, gl = note
                if not (orig and gl):
                    continue
                v, truth, how = place(note, verse, ordered, "hbo", False)
                if how != "exact":
                    continue
                truth = {i for i in truth if ordered[v][i].content}
                t = tally[held_out(verse)]
                t["notes"] += 1
                v2, guess, how2 = place((kind, "", occ, gl), verse, ordered, "hbo", True)
                if not how2:
                    t["not_placed"] += 1
                    continue
                if v2 != v:
                    t["wrong_verse"] += 1
                    t["guessed"] += len(guess)
                    continue
                t["guessed"] += len(guess)
                t["right"] += len(guess & truth)
                t["truth_of_placed"] += len(truth)
    for part, name in ((False, "development"), (True, "held out")):
        t = tally[part]
        prec = 100.0 * t["right"] / t["guessed"] if t["guessed"] else 0.0
        rec = 100.0 * t["right"] / t["truth_of_placed"] if t["truth_of_placed"] else 0.0
        print(f"{name:12} notes with both quotations {t['notes']}; English route placed "
              f"{t['notes'] - t['not_placed']}, in another verse {t['wrong_verse']}; "
              f"of the words it marked, right {prec:.1f}%; of the quoted words, found {rec:.1f}%")


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    parser = argparse.ArgumentParser(description=__doc__.split("\n\n")[0])
    parser.add_argument("--corpus", required=True)
    parser.add_argument("--cache", required=True)
    parser.add_argument("--evaluate", action="store_true")
    parser.add_argument("--no-english", action="store_true",
                        help="do not place English-only notes through the glosses")
    args = parser.parse_args()
    corpus = pathlib.Path(args.corpus)
    cache = pathlib.Path(args.cache)
    if args.evaluate:
        evaluate(corpus, load_notes(cache / NOTE_FILES["hbo"]))
        return 0
    manifest_path = corpus / "manifest.json"
    manifest = json.loads(manifest_path.read_text(encoding="utf-8")) if manifest_path.exists() else {}
    for lang, rel in NOTE_FILES.items():
        notes = load_notes(cache / rel)
        stats = collections.Counter()
        hashes = {}
        for path in sorted((corpus / lang).glob("*.tlr")):
            hashes[path.stem] = annotate(path, lang, notes, stats, not args.no_english)
        print(f"{lang}: notes {stats['notes']}; words found in the original: in a row "
              f"{stats['exact']}, with gaps {stats['loose']}; through English {stats['english']}; "
              f"not found {stats['not_found']}; placed in a neighbouring verse "
              f"{stats['moved_verse']}; word rows marked {stats['words_marked']}")
        entry = manifest.get("languages", {}).get(lang)
        if entry is not None:
            for book, digest in hashes.items():
                if book in entry.get("books", {}):
                    entry["books"][book]["sha256"] = digest
            entry["figures"] = {"source": rel, "attribution": ATTRIBUTION, "kinds": KINDS,
                                "word_attributes": ["fig", "figg", "figv"], "counts": dict(stats)}
    if manifest:
        with open(manifest_path, "w", encoding="utf-8", newline="\n") as fh:
            json.dump(manifest, fh, ensure_ascii=False, indent=1)
            fh.write("\n")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
