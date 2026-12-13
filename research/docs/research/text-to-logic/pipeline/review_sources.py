"""Census of findings and coverage gaps, separated from interpretive grammar.

Read reports only. Never copy licensing-sensitive fields from corpus JSONL.
The ledger describes entailment under a selected reading, not historical truth.
"""
from collections import Counter, defaultdict
import argparse
import json
from pathlib import Path

TL = Path(__file__).resolve().parents[1]
BASE = TL / "out/reason/full"

# Post-hoc review of this edition. No parser, profile, or proof reads this ledger.
REVIEWS = {
    "0028": "The list distributes negative predication within the description of Leviathan. Check the scope alternative and the roles of the listed implements.",
    "0031": "Darkness is treated as a participant by a shared predicate. This depends on how the closing nominal phrase is supplied.",
    "0038": "The separate clauses about building and planting combine with negative coordination to exclude another beneficiary in the speaker's account.",
    "0050": "The contrast excludes a household heir under the default referent assignment. The specific identity comes from that assignment.",
    "0069": "The universal term can itself be treated as work. The resulting class exclusion is a grounding artifact, unsuitable as a lexical claim.",
    "0110": "An abstract time is treated as a concrete participant. Do not infer a new event from this identification.",
    "0126": "The scope of the shepherds' omissions and the later self-directed feeding depend on the selected participants.",
    "0169": "Opposed movements toward the light give an exclusion within the reported account. It depends on holding the actors and predicates fixed.",
    "0222": "A negative belief conclusion within a reported exchange depends on identifying the addressees across sentences.",
    "0235": "Coming and announcing are related within the discourse. Check whether the reported object is the announced content or a co-referential person.",
    "0237": "The range of what is given is broader than the intended group of persons on some readings. Results about praying for work, glory or a relative pronoun are domain warnings.",
    "0273": "The denial conditional and the assertion of raising force the two resurrection predicates under the selected time and argument rules.",
    "0318": "The opposed infinitives distinguish willing and accomplishing. The result stays inside the embedded account.",
    "0342": "Contrasting comparison with another person yields instances under the selected referents. The precise comparison partners are uncertain.",
    "0352": "Location contrast within obligation is not a geographical finding.",
    "0430": "An instance of the surrounding group is extracted from the coordinated description.",
    "0466": "Shared homicide terms connect protections, sanctions and return rules. Legal cases and times can differ. Distinct subject and patient roles do not establish simultaneous opposed outcomes for one person.",
    "0481": "The repeated cycle supports a negative hearing predicate with collective identity held fixed.",
    "0486": "Speech to a named participant is recovered through a designation. This depends on co-reference.",
    "0487": "The positive predication depends on whether the expression names a person or evaluates an action.",
    "0593": "Interrogative and negative scope in reported speech make the polarity a poor independent factual inference.",
    "0680": "A speaking participant and addressee are linked through designations in the vision.",
    "0692": "Keep the speaker and modal scopes. The advice does not predict the future conduct of the hearers.",
    "0698": "The event belongs to the comparison in the speaker's account.",
    "0726": "The named exception yields an instance of cleansing within the reported discourse."
}


def read(p):
    return json.loads(p.read_text(encoding="utf8"))


def cell(s):
    return s.replace("|", "\\|").replace("\n", " ")


def main():
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--workers", type=int, choices=range(1, 3), default=2, help="Upper bound for this serial pass")
    ap.add_argument("--before", type=Path, help="Previous full.json export or directory of reports")
    ap.add_argument("--previous-validation", type=Path)
    ap.add_argument("--out", type=Path, default=TL/"spec/CORPUS-REVIEW.md")
    args = ap.parse_args()
    data = read(BASE/"summary.json")
    ids = {k:x["id"] for x in data["sources"] for k in x["blocks"]}
    findings, clashes, gaps, steps = [], [], [], []
    refs = defaultdict(lambda: defaultdict(list))
    counts = Counter()
    lost = Counter()
    old = set()
    if args.before and args.before.is_file():
        old = {(b["id"], x["statement"]) for b in read(args.before)["blocks"] for x in b["forced"]}
    elif args.before:
        for f in sorted(args.before.glob("*/report.json")):
            r = read(f)
            k = f.parent.name
            old.update((k,x["statement"]) for x in r["derived"])
            if r["conflict"]:
                support = r["conflict"]["support"]
                where = ", ".join(x["label"] for x in support)
                kind = "Argument deletion" if "B-ARG-DROP" in where else "Clause scope or ellipsis"
                clashes.append(f"| {ids[k]} | {where} | {kind} |")
    for x in data["runs"]:
        k = x["name"]
        path = BASE / k
        if x["status"] != "read":
            raise ValueError((k,x["status"]))
        r = read(path/"report.json")
        if r["conflict"] or not r["model_checked"]:
            raise ValueError((k,r["conflict"]))
        for i, q in enumerate(r["derived"],1):
            first = k.split("-")[0]
            if first not in REVIEWS:
                raise ValueError(f"Unreviewed result {k}")
            choices = [c["kind"]+"@"+c["anchor"]+"="+c["other"] for c in q["choices"] if not c["stands"]]
            counts["sensitive"] += bool(choices)
            old_key = (k,q["statement"])
            flag = "retained" if old_key in old else "new"
            counts[flag] += 1
            old.discard(old_key)
            support = ", ".join(a["label"] for a in q["support"])
            findings.append(f"| {ids[k]} | {k}.{i} {flag} | {cell(q['statement'])} | {support} | " +
                            (", ".join(choices) or ("none tested" if not q["choices"] else "survived tested switches")) + " |")
        for i, s in enumerate(r["steps"],1):
            if s["finding"]["holds"]:
                steps.append(f"* {ids[k]} {k} step {i}, {s['kind']} {s['target']}")
        for s in r["sentences"]:
            if s["free_vars"]:
                raise ValueError((k,s["label"]))
            if s["skipped"]:
                refs[x["key"]["file"]][tuple(s["skipped"])].append((k,s["label"]))
    unique = set()
    frequencies = defaultdict(Counter)
    # Include entire books in rule statistics, not only registered windows.
    for lang in ("hbo","grc"):
        for path in (TL/"out"/lang).glob("*.jsonl"):
            refs.setdefault(f"{lang}/{path.stem}.tlr", {})
    for file, wanted in refs.items():
        for line in (TL/"out"/file).with_suffix(".jsonl").open(encoding="utf8"):
            s = json.loads(line)
            frequencies[file[:3]].update(set(s["rules"]))
            skipped = tuple(s["skipped"])
            if skipped not in wanted:
                continue
            reasons = ", ".join(f"{a} ({b})" for a,b in s["drops"])
            for k,label in wanted.pop(skipped):
                counts["skipped"] += len(skipped)
                unique.update(skipped)
                lost.update({a:0 for a,_ in s["drops"]})
                for a,b in s["drops"]:
                    lost[a] += b
                gaps.append(f"| {ids[k]} | {label} | {len(skipped)} | {cell(reasons)} | {', '.join(skipped)} |")
        if wanted:
            raise ValueError(f"Unmatched gaps in {file}")
    (TL/"out/rule_sentences.json").write_text(json.dumps(frequencies, sort_keys=True),encoding="utf8")
    if counts["skipped"] != sum(x["skipped"] for x in data["runs"]):
        raise ValueError("Skipped token census mismatch")
    lines = ["# Full source review", "",
        f"The registry contains {len(ids)} grounded blocks. All have a model. No final block has a conflict.",
        f"The {len(findings)} forced results include {counts['sensitive']} that fail at least one tested switch.",
        f"The comparison baseline contains {len(clashes)} recorded conflicts. "
        f"{counts['retained']} conclusions recur verbatim, {counts['new']} are new and {len(old)} disappear.",
        "Labels identify the actual premise positions. The last column lists individual alternatives that break the result. Survival does not imply invariance under joint changes.",
        "", "## All forced results", "", "| Source | Block and result | Statement | Support | Alternatives |",
        "| :-- | :-- | :-- | :-- | :-- |", *findings, "", "## Interpretation review", ""]
    lines.extend(f"* {k} {note}" for k,note in REVIEWS.items() if any(f"| {k}-" in x for x in findings))
    lines.extend(["", "## Held-out observations", ""])
    current = read(TL/"out/validation.json")
    if args.before:
        prior = read(args.previous_validation or args.before.parent.parent/"full-before/validation.json")
        lines.extend(["The rate beside each hit count is the share of unmarked verses that pass the same test.",
                      "", "| Language | Test | Previous | Current |", "| :-- | :-- | :-- | :-- |"])
        def fmt(q):
            return f"{q['hit']}/{q['marked']} ({q['base']:.2%})"
        for a,b in zip(prior["notes"],current["notes"],strict=True):
            if (a["test"],a["lang"]) != (b["test"],b["lang"]):
                raise ValueError("Changed comparison")
            lines.append(f"| {a['lang']} | {a['test']} | {fmt(a['held_out'])} | {fmt(b['held_out'])} |")
        lines.extend(["","### Septuagint agreement",""])
        for a,b in zip(prior["septuagint"]["by_form"],current["septuagint"]["by_form"],strict=True):
            if a['part'] == 'held_out':
                lines.append(f"* {a['form']} moved from {a['agree']:.2%} of {a['verbs']} to {b['agree']:.2%} of {b['verbs']}")
    lines.extend(["", "## Positive discourse steps", "", *steps, "", "## Conflicting initial groundings", "",
                  "Each listed block now has a checked model." if clashes else "None.", "",
                  "| Source | Initial conflicting support | Diagnosis |", "| :-- | :-- | :-- |", *clashes,
                  "", "## Withdrawn initial results", "", "These statements no longer follow on the fresh reading." if old else "None.", ""])
    lines.extend(f"* {k} {cell(s)}" for k,s in sorted(old))
    lines.extend(["", "## All residual coverage gaps", "",
        f"{counts['skipped']} token occurrences across {len(gaps)} sentence occurrences, {len(unique)} distinct token IDs. "
        "A repeated source or overlapping block can count a sentence twice. Nested drop counts can also overlap. "
        "The kernel checks only the retained grounding. Blank predicates and unsupported groups require linguistic review.", "",
        "| Source | Sentence | Tokens | Reported construction | Token IDs |", "| :-- | :-- | :-- | :-- | :-- |", *sorted(gaps), ""])
    text = "\n".join(lines)
    if chr(8212) in text:
        raise ValueError("Forbidden punctuation")
    args.out.write_text(text,encoding="utf8",newline="\n")
    print(counts, "unique",len(unique),"dropped",len(old),"clashes",len(clashes),"steps",len(steps))
    print(lost.most_common(6))


if __name__ == "__main__":
    main()
