"""Find source words that leave no trace in the reading of their sentence.

    python -I pipeline/audit_retention.py --corpus corpus --out out \
        --lexicon lean/TextLogic/Lexicon.lean [--top 25] [--json out/retention.json]

The coverage count says a rule took a word in. It does not say the word still
shows in what the sentence is taken to say. A preposition can be taken in by
a phrase rule and then be missing from the name of the phrase, which can turn
"contrary to nature" into "nature". This audit closes that gap.

A word passes when one of these holds:

* its lemma occurs in the rendered form or in the background of its sentence;
* its lemma stands in a table of the Lean lexicon, which declares what the
  word turns into (a negative, a quantifier, a link, a particle);
* the sentence already lists the word as not read.

Every other noun, verb, adjective, adverb, numeral and preposition is
reported as lost, by class and lemma, with example verses. Pronouns,
articles and conjunctions are left out: a pronoun is replaced by what it
points to, and the other two become structure.
"""
import argparse
import collections
import json
import os
import re
import sys

AUDITED = ("noun", "verb", "adj", "adv", "num", "prep")


def lexicon_lemmas(path):
    """Every lemma named in a table of the Lean lexicon."""
    with open(path, encoding="utf-8") as fh:
        text = fh.read()
    found = set()
    for quoted in re.findall(r'"([^"\n]*)"', text):
        found.add(quoted)
        for part in quoted.split():
            found.add(part)
    return found


def sentences(path):
    """The word rows of each sentence of a row file, in order."""
    current = None
    with open(path, encoding="utf-8") as fh:
        for line in fh:
            if line.startswith("#"):
                continue
            parts = line.rstrip("\n").split("\t")
            if len(parts) < 3:
                continue
            kind = parts[1]
            if kind == "s":
                if current is not None:
                    yield current
                current = []
            elif kind == "w" and current is not None:
                attrs = {}
                for a in parts[3:]:
                    if "=" in a:
                        k, v = a.split("=", 1)
                        attrs.setdefault(k, v)
                current.append(attrs)
    if current is not None:
        yield current


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--lexicon", required=True)
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--json", default="")
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")

    declared = lexicon_lemmas(args.lexicon)
    summary = {}
    failed = False
    for lang in ("grc", "hbo"):
        total = collections.Counter()
        lost = collections.Counter()
        by_lemma = collections.Counter()
        examples = collections.defaultdict(list)
        corpus_dir = os.path.join(args.corpus, lang)
        out_dir = os.path.join(args.out, lang)
        for name in sorted(os.listdir(corpus_dir)):
            if not name.endswith(".tlr"):
                continue
            out_path = os.path.join(out_dir, name[:-4] + ".jsonl")
            with open(out_path, encoding="utf-8") as fh:
                rows = [json.loads(line) for line in fh if line.strip()]
            sents = list(sentences(os.path.join(corpus_dir, name)))
            if len(rows) != len(sents):
                print(f"{lang} {name}: {len(sents)} sentences in the corpus, {len(rows)} readings")
                failed = True
                continue
            for words, row in zip(sents, rows):
                shown = row["text"] + " " + " ".join(row.get("background_text", []))
                skipped = set(row["skipped"])
                ref = row["refs"][0] if row["refs"] else "?"
                for w in words:
                    cls = w.get("class", "")
                    if cls not in AUDITED or w.get("id", "") in skipped:
                        continue
                    lemma = w.get("lemma", "")
                    total[cls] += 1
                    if lemma in shown or lemma in declared:
                        continue
                    lost[cls] += 1
                    by_lemma[(cls, lemma)] += 1
                    if len(examples[(cls, lemma)]) < 4:
                        examples[(cls, lemma)].append(ref)
        all_total = sum(total.values())
        all_lost = sum(lost.values())
        share = 100 * all_lost / all_total if all_total else 0.0
        print(f"== {lang}: {all_total} audited words, {all_lost} leave no trace ({share:.2f}%)")
        for cls in AUDITED:
            if total[cls]:
                print(f"  {cls:5s} {total[cls]:7d} audited, {lost[cls]:6d} lost "
                      f"({100 * lost[cls] / total[cls]:.2f}%)")
        print("most often lost:")
        for (cls, lemma), n in by_lemma.most_common(args.top):
            print(f"  {n:6d}  {cls:5s} {lemma}  e.g. {examples[(cls, lemma)]}")
        summary[lang] = {
            "audited": all_total,
            "lost": all_lost,
            "by_class": {cls: {"audited": total[cls], "lost": lost[cls]} for cls in AUDITED},
            "most_lost": [
                {"class": cls, "lemma": lemma, "count": n, "examples": examples[(cls, lemma)]}
                for (cls, lemma), n in by_lemma.most_common(200)
            ],
        }
    if args.json:
        with open(args.json, "w", encoding="utf-8") as fh:
            json.dump(summary, fh, ensure_ascii=False, indent=1)
            fh.write("\n")
    return 1 if failed else 0


if __name__ == "__main__":
    sys.exit(main())
