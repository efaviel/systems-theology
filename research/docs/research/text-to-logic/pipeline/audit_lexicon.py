"""Check every lemma in the Lean function-word tables against the corpus.

A lemma in `TextLogic/Lexicon.lean` that never occurs in the row files can
never fire a rule. The usual cause is a spelling difference that the eye does
not see (the order of Hebrew vowel points, a different final sigma, a variant
accent). This script lists such entries and, where it can, the corpus lemma
that differs only in the order or composition of combining marks.

    python -I pipeline/audit_lexicon.py --corpus corpus --lexicon lean/TextLogic/Lexicon.lean

Exit status is 1 when a lemma is missing, so the check can gate a release.
With `--fix` the lexicon file is rewritten with the corpus spelling wherever
exactly one corpus lemma matches after normalization.
"""
import argparse
import collections
import os
import re
import sys
import unicodedata


def corpus_lemmas(root, lang):
    counts = collections.Counter()
    folder = os.path.join(root, lang)
    for name in sorted(os.listdir(folder)):
        with open(os.path.join(folder, name), encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("#"):
                    continue
                parts = line.rstrip("\n").split("\t")
                if parts[1] != "w":
                    continue
                for attr in parts[3:]:
                    if attr.startswith("lemma="):
                        counts[attr[6:]] += 1
                        break
    return counts


def lexicon_blocks(text):
    """Yield (language code, block text) for the two tables."""
    starts = [(m.start(), m.group(1)) for m in re.finditer(r"^def (greekLex|hebrewLex) : Lex where", text, re.M)]
    for i, (pos, name) in enumerate(starts):
        end = starts[i + 1][0] if i + 1 < len(starts) else text.index("end TextLogic", pos)
        yield ("grc" if name == "greekLex" else "hbo"), pos, end


def strip_comments(block):
    return re.sub(r"--[^\n]*", "", block)


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--lexicon", required=True)
    ap.add_argument("--fix", action="store_true")
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")

    with open(args.lexicon, encoding="utf-8") as fh:
        text = fh.read()

    missing_total = 0
    replacements = []
    for lang, start, end in lexicon_blocks(text):
        counts = corpus_lemmas(args.corpus, lang)
        by_norm = collections.defaultdict(list)
        for lemma in counts:
            by_norm[unicodedata.normalize("NFD", lemma)].append(lemma)
        block = strip_comments(text[start:end])
        entries = set(re.findall(r'"([^"\n]*)"', block))
        checked = 0
        for entry in sorted(entries):
            # an entry may be several lemmas written as one conjunction
            for part in entry.split(" "):
                if not part or part.isascii():
                    continue
                checked += 1
                if part in counts:
                    continue
                candidates = by_norm.get(unicodedata.normalize("NFD", part), [])
                if len(candidates) == 1:
                    print(f"{lang}  spelling  {part!r} -> {candidates[0]!r} ({counts[candidates[0]]} uses)")
                    replacements.append((part, candidates[0]))
                else:
                    print(f"{lang}  MISSING   {part}  {[hex(ord(c)) for c in part]}")
                    missing_total += 1
        print(f"{lang}: {checked} lemmas checked")

    if args.fix and replacements:
        for old, new in replacements:
            text = text.replace(old, new)
        with open(args.lexicon, "w", encoding="utf-8", newline="") as fh:
            fh.write(text)
        print(f"rewrote {len(replacements)} spellings")
    elif replacements:
        missing_total += len(replacements)
    return 1 if missing_total else 0


if __name__ == "__main__":
    sys.exit(main())
