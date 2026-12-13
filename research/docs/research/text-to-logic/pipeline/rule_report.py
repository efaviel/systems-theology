"""How often each rule fires, and where.

    python -I pipeline/rule_report.py --out out
    python -I pipeline/rule_report.py --out out --rule R-SAID-FRAGMENT --show 20
    python -I pipeline/rule_report.py --out out --before out.prev --show 30

The first form counts, per language, the sentences in which each rule fired.
The second lists the sentences of one rule, with the words left unread and
the free variables of each. The third compares two runs sentence by sentence
(same corpus, two versions of the rules) and lists what changed: sentences
that lost or gained a full reading, sentences that lost or gained a free
variable, and how many logical forms differ. A rule change is accepted on
this comparison, not on the totals alone.
"""
import argparse
import collections
import json
import pathlib
import runpy
import sys


def readings(folder):
    for path in sorted(pathlib.Path(folder).glob("*.jsonl")):
        with open(path, encoding="utf-8") as fh:
            for i, line in enumerate(fh):
                line = line.strip()
                if line:
                    yield f"{path.name}#{i}", json.loads(line)


def is_full(r):
    return not r.get("skipped") and int(r.get("unread", 0)) == 0


def label(r):
    return " ".join(r.get("refs", []))


def count_rules(out, langs):
    for lang in langs:
        seen = collections.Counter()
        total = 0
        for _, r in readings(out / lang):
            total += 1
            for rule in set(r.get("rules", [])):
                seen[rule] += 1
        print(f"== {lang}: {total} sentences, {len(seen)} rules")
        for rule, n in sorted(seen.items(), key=lambda kv: (-kv[1], kv[0])):
            print(f"  {n:7d}  {rule}")


def show_rule(out, langs, rule, show):
    for lang in langs:
        hits = [(k, r) for k, r in readings(out / lang) if rule in r.get("rules", [])]
        short = [x for x in hits if not is_full(x[1])]
        free = [x for x in hits if x[1].get("free_vars")]
        print(f"== {lang}: {rule} in {len(hits)} sentences; "
              f"{len(short)} not fully read, {len(free)} with a free variable")
        for _, r in hits[:show]:
            mark = "" if is_full(r) else "  [not fully read]"
            print(f"  {label(r)}{mark}")
            print(f"      {r.get('text', '')[:300]}")


def sayings(records):
    """Count literal empty contents separately from explicitly unread speech."""
    def walk(x):
        if isinstance(x, list):
            for part in x:
                yield from walk(part)
        elif isinstance(x, dict):
            if x.get("op") == "attitude" and x["class"] == "SAY":
                yield x["content"]["op"]
            for child in x.values():
                yield from walk(child)
    return collections.Counter(op for r in records for op in walk([r["form"], *r["background"]]))


def stamp(out):
    """Bind a fresh local corpus run to the same sources as held-out validation."""
    root = pathlib.Path(__file__).resolve().parents[1]
    coverage = out / "coverage.json"
    if out.resolve() != root / "out" or not coverage.exists():
        return
    digest, files = runpy.run_path(str(root / "pipeline/validate.py"))["rule_hash"](root / "lean")
    data = json.loads(coverage.read_text(encoding="utf-8"))
    if data.get("rules_sha256", digest) != digest or any(
            (root / "lean" / f).stat().st_mtime_ns > coverage.stat().st_mtime_ns for f in files):
        raise ValueError("Stale coverage. Rebuild textlogic and rerun corpus first.")
    if "rules_sha256" not in data:
        data["rules_sha256"] = digest
        coverage.write_text(json.dumps(data, ensure_ascii=False) + "\n", encoding="utf-8", newline="\n")
    print(f"rules sha256 {digest}")


def compare(out, before, langs, show):
    for lang in langs:
        old = dict(readings(before / lang))
        new = dict(readings(out / lang))
        if not new or new.keys() != old.keys() or any(
                old[k]["refs"] != r["refs"] or old[k]["words"] != r["words"] for k, r in new.items()):
            raise ValueError(f"{lang} comparison requires matching sentence rows")
        keys = list(new)
        a, b = sayings(old.values()), sayings(new.values())
        lost = [k for k in keys if is_full(old[k]) and not is_full(new[k])]
        gained = [k for k in keys if not is_full(old[k]) and is_full(new[k])]
        free_new = [k for k in keys if new[k].get("free_vars") and not old[k].get("free_vars")]
        free_gone = [k for k in keys if old[k].get("free_vars") and not new[k].get("free_vars")]
        changed = [k for k in keys if old[k].get("text") != new[k].get("text")]
        print(f"== {lang}: {len(keys)} sentences compared, {len(changed)} forms differ")
        print(f"   full reading lost in {len(lost)}, gained in {len(gained)}; "
              f"free variable new in {len(free_new)}, gone in {len(free_gone)}")
        print(f"   empty SAY {a['true']} -> {b['true']}, unread SAY {a['unread']} -> {b['unread']}")
        why = collections.Counter()
        for k in lost:
            for rule in set(new[k].get("rules", [])) - set(old[k].get("rules", [])):
                why[rule] += 1
        if why:
            print("   rules new in the sentences that lost a full reading:")
            for rule, n in why.most_common(12):
                print(f"     {n:5d}  {rule}")
        for title, ks in (("lost", lost), ("free variable new", free_new)):
            for k in ks[:show]:
                print(f"   {title}: {label(new[k])}")
                print(f"       was  {old[k].get('text', '')[:260]}")
                print(f"       now  {new[k].get('text', '')[:260]}")
        if show and changed:
            rest = [k for k in changed if k not in lost and k not in free_new]
            for k in rest[:show]:
                print(f"   changed: {label(new[k])}")
                print(f"       was  {old[k].get('text', '')[:260]}")
                print(f"       now  {new[k].get('text', '')[:260]}")


def main():
    sys.stdout.reconfigure(encoding="utf-8")
    ap = argparse.ArgumentParser()
    ap.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    ap.add_argument("--out", required=True)
    ap.add_argument("--stamp", action="store_true", help="stamp a fresh local coverage run without a baseline")
    ap.add_argument("--before", help="an earlier run to compare with")
    ap.add_argument("--rule")
    ap.add_argument("--lang", action="append")
    ap.add_argument("--show", type=int, default=0)
    a = ap.parse_args()
    out = pathlib.Path(a.out)
    langs = a.lang or sorted(p.name for p in out.iterdir() if p.is_dir() and any(p.glob("*.jsonl")))
    if a.before:
        compare(out, pathlib.Path(a.before), langs, a.show)
        stamp(out)
    elif a.stamp:
        stamp(out)
    elif a.rule:
        show_rule(out, langs, a.rule, a.show or 10)
    else:
        count_rules(out, langs)


if __name__ == "__main__":
    main()
