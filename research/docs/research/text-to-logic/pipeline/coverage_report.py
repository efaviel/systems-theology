"""Say which words the rules did not read, grouped by what they are.

    python -I pipeline/coverage_report.py --corpus corpus --out out [--top 30]

For every word id listed as skipped in `out/<lang>/*.jsonl` the script looks
up the word's row in `corpus/` and counts by word class, role, the rule of
the group it stands in, and lemma. It also counts the notes of unread nodes
and the sentences that still hold a free variable. The output is the work
list for the rule set: the biggest group is the next rule to write.
"""
import argparse
import collections
import json
import os
import sys


def load_words(folder):
    """id -> (class, type, role, lemma, parent rule, parent class, parent role)."""
    info = {}
    for name in sorted(os.listdir(folder)):
        stack = []
        with open(os.path.join(folder, name), encoding="utf-8") as fh:
            for line in fh:
                if line.startswith("#"):
                    continue
                parts = line.rstrip("\n").split("\t")
                depth, kind = int(parts[0]), parts[1]
                attrs = {}
                for a in parts[3:]:
                    if "=" in a:
                        k, v = a.split("=", 1)
                        attrs.setdefault(k, v)
                del stack[depth:]
                if kind == "w":
                    parent = stack[-1] if stack else {}
                    info[attrs.get("id", "")] = (
                        attrs.get("class", ""), attrs.get("type", ""), attrs.get("role", ""),
                        attrs.get("lemma", ""), parent.get("rule", ""), parent.get("class", ""),
                        parent.get("role", ""))
                else:
                    stack.append(attrs)
    return info


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument("--corpus", required=True)
    ap.add_argument("--out", required=True)
    ap.add_argument("--top", type=int, default=25)
    ap.add_argument("--brief", action="store_true", help="only the places where words were left unread")
    args = ap.parse_args()
    sys.stdout.reconfigure(encoding="utf-8")

    for lang in ("grc", "hbo"):
        info = load_words(os.path.join(args.corpus, lang))
        by_class = collections.Counter()
        by_parent = collections.Counter()
        by_lemma = collections.Counter()
        examples = collections.defaultdict(list)
        notes = collections.Counter()
        drops = collections.Counter()
        drop_refs = collections.defaultdict(list)
        free = []
        total = skipped = 0
        folder = os.path.join(args.out, lang)
        for name in sorted(os.listdir(folder)):
            with open(os.path.join(folder, name), encoding="utf-8") as fh:
                for line in fh:
                    r = json.loads(line)
                    total += r["words"]
                    skipped += len(r["skipped"])
                    for note, count in r.get("drops", []):
                        drops[note] += count
                        if len(drop_refs[note]) < 4 and r["refs"]:
                            drop_refs[note].append(r["refs"][0])
                    if r["free_vars"]:
                        free.append(r["refs"][0] if r["refs"] else "?")
                    for wid in r["skipped"]:
                        cls, typ, role, lemma, prule, pcls, prole = info.get(wid, ("?",) * 7)
                        by_class[(cls, typ, role)] += 1
                        by_parent[(pcls, prule, prole, cls, role)] += 1
                        if len(examples[(pcls, prule, prole, cls, role)]) < 4 and r["refs"]:
                            examples[(pcls, prule, prole, cls, role)].append(r["refs"][0])
                        by_lemma[(lemma, cls, role)] += 1
                    stack = [r["form"]] + r["background"]
                    while stack:
                        f = stack.pop()
                        if not isinstance(f, dict):
                            continue
                        if f.get("op") == "unread":
                            notes[f["note"]] += 1
                        for v in f.values():
                            if isinstance(v, dict):
                                stack.append(v)
        print(f"== {lang}: {total} words, {skipped} not read ({100 * skipped / total:.1f}%)")
        print("left unread at (words):")
        for k, c in drops.most_common(args.top * 2):
            print(f"  {c:6d}  {k}  e.g. {drop_refs[k]}")
        if args.brief:
            print("unread notes:", notes.most_common())
            print("free variables:", len(free), free[:12])
            continue
        print("by class, type, role:")
        for k, n in by_class.most_common(args.top):
            print(f"  {n:6d}  {k}")
        print("by parent class, parent rule, parent role, word class, word role:")
        for k, n in by_parent.most_common(args.top):
            print(f"  {n:6d}  {k}  e.g. {examples[k]}")
        print("by lemma:")
        for k, n in by_lemma.most_common(args.top):
            print(f"  {n:6d}  {k}")
        print("unread notes:", notes.most_common())
        print("free variables:", len(free), free[:12])


if __name__ == "__main__":
    main()
