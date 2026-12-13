"""Score the readings against judgments made by other people.

Nothing here was used to write the rules. Three outside sources, all inside
the treebank cache already:

  1. unfoldingWord Translation Notes (figures of speech), shipped with the
     MACULA repositories under sources/door43: translators' notes that mark a
     verse as holding a rhetorical question, a past form used for the future,
     a hypothetical, a double negative, an imperative, a quotation inside a
     quotation.
  2. The Septuagint (Rahlfs 1935, CCAT morphology, Text-Fabric files): for
     each Hebrew verb, the tense the Greek translators chose. MACULA Hebrew
     carries the aligned Greek word on each Hebrew word.
  3. The treebank itself, for counts of what was read at all.

Discipline:

  * Every verse falls in the development part or the held-out part by a hash
    of its reference (one verse in five is held out). Examples are printed
    from the development part only. Held-out verses are scored and never
    shown, so that the rules cannot be tuned to them by looking.
  * Every score comes with a comparison: the rate at which the same test
    passes on verses the notes do not mark, or the score of the textbook
    default for the verb form.
  * The report records a hash of the rule sources. A score belongs to that
    version of the rules and to no other.

Usage:

  python -I pipeline/validate.py --out out --corpus corpus --lean lean \
      --cache ../../../.treebank_cache [--show 5] [--json out/validation.json]
"""

from __future__ import annotations

import argparse
import collections
import csv
import hashlib
import json
import sys
import unicodedata
from pathlib import Path

HELD_OUT_ONE_IN = 5


def held_out(verse: str) -> bool:
    return int(hashlib.sha256(verse.encode("utf-8")).hexdigest(), 16) % HELD_OUT_ONE_IN == 0


def rule_hash(lean: Path) -> tuple[str, list[str]]:
    """A hash of every source file that decides a reading. The reasoning
    modules work on finished readings and are left out."""
    files = sorted(
        p for p in (lean / "TextLogic").rglob("*.lean")
        if "Data" not in p.parts and "Reason" not in p.parts and "Overlay" not in p.parts
        and p.name not in {"Evidence.lean", "Overlay.lean", "OverlayTests.lean", "Diff.lean"}
    )
    h = hashlib.sha256()
    for p in files:
        h.update(p.relative_to(lean).as_posix().encode("utf-8"))
        h.update(b"\0")
        h.update(p.read_bytes().replace(b"\r\n", b"\n"))
        h.update(b"\0")
    return h.hexdigest(), [p.relative_to(lean).as_posix() for p in files]


# ---------------------------------------------------------------- readings

def walk(form, under=()):
    """Every node of a form with the operators above it."""
    if isinstance(form, dict):
        op = form.get("op")
        if op:
            yield form, under
        inner = under + ((op, form.get("kind", "")),) if op else under
        for v in form.values():
            yield from walk(v, inner)
    elif isinstance(form, list):
        for v in form:
            yield from walk(v, under)


class Sentence:
    __slots__ = ("refs", "text", "ops", "choices", "rules", "level", "atoms", "lang")

    def __init__(self, r: dict, lang: str):
        self.lang = lang
        self.refs = r["refs"]
        self.text = r["text"] + " " + " ".join(r.get("background_text", []))
        self.rules = r["rules"]
        self.choices = r["choices"]
        self.level = int(r.get("quote_level", 0))
        self.ops = collections.Counter()
        self.atoms = []  # (pred, time, prospective)
        nested = False
        for node, under in walk([r["form"]] + r.get("background", [])):
            op = node["op"]
            self.ops[(op, node.get("kind", ""))] += 1
            self.ops[op] += 1
            if op == "attitude" and any(u[0] == "attitude" for u in under):
                nested = True
            if op == "atom":
                a = node["atom"]
                prospective = any(u[0] == "modal" and u[1] in ("MUST", "WISH") for u in under)
                self.atoms.append((a["pred"], a["time"], prospective))
        if nested:
            self.ops["nested-attitude"] += 1


def load_readings(out: Path):
    """Sentences per language and book file, in corpus order."""
    books = {}
    for lang in ("grc", "hbo"):
        for path in sorted((out / lang).glob("*.jsonl")):
            with path.open(encoding="utf-8") as f:
                books[(lang, path.stem)] = [Sentence(json.loads(line), lang) for line in f]
    return books


# ------------------------------------------------- translation-note tests

def is_question(s: Sentence) -> bool:
    return s.ops["ask"] > 0 or any(c["kind"] == "question" for c in s.choices) or any(
        r.startswith("R-QUESTION") for r in s.rules)


def offers_rhetorical(s: Sentence) -> bool:
    return any(c["kind"] == "question" for c in s.choices) or any(
        r.startswith("R-QUESTION-EXPECTS") or r.startswith("R-QUESTION-RHETORICAL") for r in s.rules)


def offers_future_for_past(s: Sentence) -> bool:
    return any(
        c["kind"] == "time" and any(o["label"] == "future" for o in c["options"])
        and any(o["label"] in ("past", "present") for o in c["options"])
        for c in s.choices)


def takes_future_for_past(s: Sentence) -> bool:
    return any(
        c["kind"] == "time" and c["taken"] == "future"
        and any(o["label"] in ("past", "present") for o in c["options"])
        for c in s.choices)


def has_condition(s: Sentence) -> bool:
    return s.ops["if"] > 0


def two_negatives(s: Sentence) -> bool:
    return s.ops["not"] >= 2 or any("NEG-EMPH" in r or "DOUBLE" in r for r in s.rules)


def has_command(s: Sentence) -> bool:
    return s.ops[("modal", "MUST")] > 0 or s.ops[("modal", "WISH")] > 0 or any(
        c["kind"] == "force" for c in s.choices)


def saying_in_saying(s: Sentence) -> bool:
    return s.level >= 3 or s.ops["nested-attitude"] > 0 or (s.level >= 2 and s.ops["attitude"] > 0)


NOTE_TESTS = [
    ("figs-rquestion", "read as a question", is_question),
    ("figs-rquestion", "a rhetorical reading is offered", offers_rhetorical),
    ("figs-pastforfuture", "a future reading of a past or present form is offered", offers_future_for_past),
    ("figs-pastforfuture", "the future reading is the one taken", takes_future_for_past),
    ("figs-hypo", "read with a condition", has_condition),
    ("figs-doublenegatives", "two negatives are kept", two_negatives),
    ("figs-imperative", "read as a command or wish", has_command),
    ("figs-quotesinquotes", "a saying inside a saying", saying_in_saying),
]


def load_notes(path: Path):
    """Verse to the set of tags the notes give it."""
    csv.field_size_limit(10 ** 9)
    tags = collections.defaultdict(set)
    with path.open(encoding="utf-8", newline="") as f:
        rd = csv.reader(f, delimiter="\t", quoting=csv.QUOTE_NONE)
        head = next(rd)
        for row in rd:
            d = dict(zip(head, row))
            tags[d.get("VerseId", "").strip()].add(d.get("SupportReference", "").strip())
    return tags


def next_verse(v: str) -> str:
    book, cv = v.rsplit(" ", 1)
    c, n = cv.split(":")
    return f"{book} {c}:{int(n) + 1}" if n.isdigit() else v


def score_notes(books, notes, lang: str, show: int):
    """Hit rate on marked verses against the rate on unmarked ones."""
    by_verse = collections.defaultdict(list)
    for (lg, _), sentences in books.items():
        if lg != lang:
            continue
        for s in sentences:
            for ref in s.refs:
                by_verse[ref].append(s)
    # Hebrew numbering runs one verse ahead of the English in places (psalm
    # titles, chapter breaks), so a Hebrew verse is tested with the next one.
    window = (lambda v: by_verse.get(v, []) + by_verse.get(next_verse(v), [])) if lang == "hbo" \
        else (lambda v: by_verse.get(v, []))
    results = []
    for tag, what, test in NOTE_TESTS:
        marked = [v for v, ts in notes.items() if tag in ts and v in by_verse]
        missing = sum(1 for v, ts in notes.items() if tag in ts and v not in by_verse)
        unmarked = [v for v in by_verse if tag not in notes.get(v, ())]
        row = {"tag": tag, "test": what, "lang": lang, "not_found": missing}
        for part, keep in (("dev", lambda v: not held_out(v)), ("held_out", held_out)):
            m = [v for v in marked if keep(v)]
            u = [v for v in unmarked if keep(v)]
            hit = sum(1 for v in m if any(test(s) for s in window(v)))
            base = sum(1 for v in u if any(test(s) for s in window(v)))
            row[part] = {
                "marked": len(m), "hit": hit, "rate": round(hit / len(m), 4) if m else None,
                "unmarked": len(u), "base": round(base / len(u), 4) if u else None,
            }
        results.append(row)
        if show:
            misses = [v for v in marked if not held_out(v) and not any(test(s) for s in window(v))]
            for v in sorted(misses)[:show]:
                texts = " | ".join(s.text[:160] for s in window(v)[:2])
                print(f"    dev miss [{tag}: {what}] {v}: {texts}")
    return results


# ------------------------------------------------------------ Septuagint

def read_tf(path: Path):
    """Values of a Text-Fabric node feature, by node number."""
    values = {}
    node = 0
    with path.open(encoding="utf-8") as f:
        in_header = True
        for line in f:
            line = line.rstrip("\n")
            if in_header:
                if line.startswith("@"):
                    continue
                in_header = False
                if line == "":
                    continue
            if "\t" in line:
                where, value = line.split("\t", 1)
                node = int(where.split("-")[0]) if where else node + 1
            else:
                node += 1
                value = line
            if value:
                values[node] = value
    return values


def plain(word: str) -> str:
    """A Greek form without accents, breathings, case or punctuation."""
    s = unicodedata.normalize("NFD", word.lower())
    s = "".join(ch for ch in s if unicodedata.category(ch).startswith("L"))
    return s.replace("ς", "σ")


def lxx_forms(tf: Path):
    """Form to (tense, share) where one indicative tense owns the form."""
    words = read_tf(tf / "word.tf")
    tense = read_tf(tf / "tense.tf")
    mood = read_tf(tf / "mood.tf")
    seen = collections.defaultdict(collections.Counter)
    for node, w in words.items():
        seen[plain(w)][(mood.get(node, ""), tense.get(node, ""))] += 1
    table = {}
    for form, counts in seen.items():
        (m, t), n = counts.most_common(1)[0]
        total = sum(counts.values())
        if t and n / total >= 0.9:
            table[form] = (m, t)
    moods = collections.Counter(m for m, _ in table.values())
    tenses = collections.Counter(t for _, t in table.values())
    return table, moods, tenses


def corpus_verbs(corpus: Path):
    """Hebrew finite verbs per book file and sentence: id, lemma, form type, Greek word, verse."""
    books = {}
    for path in sorted((corpus / "hbo").glob("*.tlr")):
        sentences = []
        with path.open(encoding="utf-8") as f:
            for line in f:
                parts = line.rstrip("\n").split("\t")
                if len(parts) < 3 or line.startswith("#"):
                    continue
                kind = parts[1]
                if kind == "s":
                    sentences.append([])
                elif kind == "w" and sentences:
                    a = dict(p.split("=", 1) for p in parts[3:] if "=" in p)
                    if a.get("class") == "verb" and a.get("type") in ("qatal", "weqatal", "yiqtol", "wayyiqtol") \
                            and a.get("greek"):
                        sentences[-1].append(
                            (a["id"], a.get("lemma", ""), a["type"], a["greek"], a.get("ref", "").split("!")[0]))
        books[path.stem] = sentences
    return books


TEXTBOOK_FUTURE = {"qatal": False, "wayyiqtol": False, "yiqtol": True, "weqatal": True}


def score_lxx(books, corpus: Path, tf: Path, show: int):
    table, moods, tenses = lxx_forms(tf)
    verbs = corpus_verbs(corpus)
    cells = collections.Counter()
    prophetic = collections.Counter()
    skipped = collections.Counter()
    examples = []
    for stem, sentences in verbs.items():
        readings = books.get(("hbo", stem))
        if readings is None or len(readings) != len(sentences):
            skipped["book without matching sentence count"] += 1
            continue
        for words, s in zip(sentences, readings):
            choice_at = {c["anchor"]: c for c in s.choices if c["kind"] == "time"}
            for wid, lemma, vtype, greek, verse in words:
                hit = table.get(plain(greek.split(" ")[0]))
                if hit is None:
                    skipped["Greek form unknown or shared between tenses"] += 1
                    continue
                m, t = hit
                if not m.lower().startswith("ind"):
                    skipped["Greek verb not indicative"] += 1
                    continue
                times = {(time, pro) for pred, time, pro in s.atoms if pred == lemma}
                c = choice_at.get(wid)
                if c is not None:
                    ours_future = c["taken"] == "future"
                    offered = any(o["label"] == "future" for o in c["options"])
                elif times:
                    futures = {time == "fut" or pro for time, pro in times}
                    if len(futures) != 1:
                        skipped["verb twice in the sentence with two readings"] += 1
                        continue
                    ours_future = futures.pop()
                    offered = ours_future
                else:
                    skipped["verb not found in the reading"] += 1
                    continue
                lxx_future = t.lower().startswith("fut")
                part = "held_out" if held_out(verse) else "dev"
                cells[(part, vtype, ours_future, lxx_future)] += 1
                if vtype == "qatal" and lxx_future:
                    prophetic[(part, "taken" if ours_future else "offered" if offered else "missed")] += 1
                    if part == "dev" and not ours_future and not offered and len(examples) < show:
                        examples.append(f"    dev miss [qatal, Septuagint future] {verse} {lemma} ~ {greek}: {s.text[:150]}")
    for e in examples:
        print(e)
    results = {"moods": dict(moods.most_common(8)), "tenses": dict(tenses.most_common(10)),
               "skipped": dict(skipped), "by_form": [], "past_form_future_sense": {}}
    for part in ("dev", "held_out"):
        for vtype in ("qatal", "wayyiqtol", "yiqtol", "weqatal"):
            n = {(o, l): cells[(part, vtype, o, l)] for o in (True, False) for l in (True, False)}
            total = sum(n.values())
            if not total:
                continue
            agree = n[(True, True)] + n[(False, False)]
            default = TEXTBOOK_FUTURE[vtype]
            base = n[(True, default)] + n[(False, default)] if default else n[(True, False)] + n[(False, False)]
            results["by_form"].append({
                "part": part, "form": vtype, "verbs": total,
                "agree": round(agree / total, 4), "textbook_default": round(base / total, 4),
                "ours_future_lxx_future": n[(True, True)], "ours_future_lxx_other": n[(True, False)],
                "ours_other_lxx_future": n[(False, True)], "ours_other_lxx_other": n[(False, False)],
            })
        results["past_form_future_sense"][part] = {
            k: prophetic[(part, k)] for k in ("taken", "offered", "missed")}
    return results


# ----------------------------------------------------------------- report

def pct(x):
    return "   -  " if x is None else f"{100 * x:5.1f}%"


def main() -> int:
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    ap.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    ap.add_argument("--out", type=Path, required=True)
    ap.add_argument("--corpus", type=Path, required=True)
    ap.add_argument("--lean", type=Path, required=True)
    ap.add_argument("--cache", type=Path, required=True)
    ap.add_argument("--show", type=int, default=0, help="development misses to print per test")
    ap.add_argument("--json", type=Path)
    args = ap.parse_args()

    digest, files = rule_hash(args.lean)
    print(f"rules  sha256 {digest}  ({len(files)} files)")
    books = load_readings(args.out)

    note_files = {
        "grc": args.cache / "macula-greek" / "sources" / "door43" / "figures-of-speech" / "UTN-figures-of-speech-NT.tsv",
        "hbo": args.cache / "macula-hebrew" / "sources" / "door43" / "UTN-figures-of-speech-OT.tsv",
    }
    note_results = []
    for lang, path in note_files.items():
        if path.exists():
            note_results += score_notes(books, load_notes(path), lang, args.show)
        else:
            print(f"  (no notes at {path})")

    print("\nTranslators' notes: share of marked verses that pass, against unmarked verses")
    print(f"  {'tag':22} {'lang':4} {'test':55} {'dev':>18} {'held out':>18}")
    for r in note_results:
        d, h = r["dev"], r["held_out"]
        print(f"  {r['tag']:22} {r['lang']:4} {r['test']:55} "
              f"{pct(d['rate'])} vs {pct(d['base'])} n={d['marked']:<4} "
              f"{pct(h['rate'])} vs {pct(h['base'])} n={h['marked']}")

    tf = args.cache / "lxx_rahlfs" / "LXX-main" / "tf" / "1935"
    lxx = None
    if tf.exists():
        lxx = score_lxx(books, args.corpus, tf, args.show)
        print("\nSeptuagint: is the verb future? Our reading against the translators' tense")
        print(f"  {'part':9} {'form':10} {'verbs':>7} {'agree':>7} {'textbook default':>17}   both-fut  ours-only  lxx-only  neither")
        for r in lxx["by_form"]:
            print(f"  {r['part']:9} {r['form']:10} {r['verbs']:7} {pct(r['agree'])} {pct(r['textbook_default']):>17}   "
                  f"{r['ours_future_lxx_future']:8} {r['ours_future_lxx_other']:10} "
                  f"{r['ours_other_lxx_future']:9} {r['ours_other_lxx_other']:8}")
        print("  past form (qatal) that the Septuagint renders as future:")
        for part, c in lxx["past_form_future_sense"].items():
            total = sum(c.values())
            if total:
                print(f"    {part:9} {total:5} verbs: future taken {c['taken']} ({100 * c['taken'] / total:.1f}%), "
                      f"future offered as the alternative {c['offered']} ({100 * c['offered'] / total:.1f}%), "
                      f"not offered {c['missed']} ({100 * c['missed'] / total:.1f}%)")
        print(f"  left out: {lxx['skipped']}")
    else:
        print(f"  (no Septuagint at {tf})")

    if args.json:
        args.json.write_text(json.dumps({
            "rules_sha256": digest, "rule_files": files, "held_out_one_in": HELD_OUT_ONE_IN,
            "notes": note_results, "septuagint": lxx,
        }, ensure_ascii=False, indent=1) + "\n", encoding="utf-8")
        print(f"\nwritten to {args.json}")
    return 0


if __name__ == "__main__":
    raise SystemExit(main())
