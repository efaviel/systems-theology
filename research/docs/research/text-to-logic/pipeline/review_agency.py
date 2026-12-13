"""Compare two local Bible runs and inspect the Chapter 5 sentence windows."""
import argparse
import json
from pathlib import Path
from collections import Counter

TL = Path(__file__).resolve().parents[1]
OUT = TL / "out"
WINDOWS = dict(EXO="4:10-21 7 8 9 10 11 12 13 14", DEU="30:1-20", JOS="24:14-19",
    EZK="18:31 36:25-27", JER="17:9-10 18:1-10", JHN="5:39-40 6:44 6:65 8:31-36",
    LUK="24:31-45", ACT="16:14-15", ROM="6:12-23 7:14-25 8:1-4 8:18-25 9:14-24 11:23-36",
    GAL="5:13-25", PHP="2:12-16 2:25-30", HEB="3:7-19 12:1-11", JAS="1:13-17",
    **{"1CO": "10:13 15:9-11", "2TI": "2:20-21"})


def included(ref):
    book, verse = ref.split(" ")
    c, v = verse.split(":")
    for spec in WINDOWS.get(book, "").split():
        if spec == c:
            return True
        if spec.startswith(c + ":"):
            r = spec.split(":")[1].split("-")
            if int(r[0]) <= int(v) <= int(r[-1]):
                return True
    return False


def read(path):
    return json.loads(path.read_text(encoding="utf8"))


def run(old):
    changed, audited, counts = [], [], Counter()
    for lang in ("grc", "hbo"):
        for path in sorted((OUT / lang).glob("*.jsonl")):
            source = path.relative_to(OUT)
            recovered = {}
            with (old/source).open(encoding="utf8") as before, path.open(encoding="utf8") as after:
                for i, (a, b) in enumerate(zip(map(json.loads, before), map(json.loads, after), strict=True), 1):
                    assert a["refs"] == b["refs"] and a["words"] == b["words"] and not b["free_vars"]
                    counts[lang] += 1
                    row = dict(file=str(source.as_posix()), line=i, refs=b["refs"])
                    if any(map(included, b["refs"])):
                        audited.append(dict(**row, text=b["text"], skipped=b["skipped"], rules=b["rules"]))
                    assert set(b["skipped"]) <= set(a["skipped"]), row
                    # Retain compact surface forms as well as every changed syntax tree.
                    keys = sorted(k for k in a if k != "senses" and a[k] != b[k])
                    if not keys:
                        continue
                    keys = sorted(set(keys + ["text"]))
                    counts[lang + "_changed_text"] += int(a["text"] != b["text"])
                    item = dict(**row, before={k:a[k] for k in keys}, after={k:b[k] for k in keys}, recovered=[])
                    changed.append(item)
                    for token in set(a["skipped"]) - set(b["skipped"]):
                        recovered[token] = item
            if recovered:
                for line in (TL/"corpus"/source.with_suffix(".tlr")).open(encoding="utf8"):
                    if "\tw\t" not in line:
                        continue
                    parts = line.rstrip().split("\t")
                    fields = dict(x.split("=",1) for x in parts[3:] if x.startswith(("id=","ref=","morph=","lemma=")))
                    if fields["id"] in recovered:
                        recovered.pop(fields["id"])["recovered"].append(dict(word=parts[2], **fields))
                        counts[lang+"_recovered"] += 1
                assert not recovered, list(recovered)
    baseline = read(old/"before-full.json")
    data = read(OUT/"reason/full/summary.json")
    current = {}
    for run in data["runs"]:
        key = run["name"]
        report = read(OUT/"reason/full"/key/"report.json")
        current[key] = dict(skipped=run["skipped"], forced=[dict(statement=x["statement"],
            support=[y["label"] for y in x["support"]], choices=x["choices"], checked=x["choices_checked"])
            for x in report["derived"]])
    previous = {b["id"]:dict(skipped=b["skipped"],forced=[{k:v for k,v in x.items() if k!="theorem"}
                 for x in b["forced"]]) for b in baseline["blocks"]}
    assert previous.keys() <= current.keys()
    changes = {k:dict(previous=previous.get(k), current=v) for k,v in current.items() if previous.get(k)!=v}
    for group, obj in [("previous",previous), ("current",current)]:
        counts[group+"_blocks"] = len(obj)
        counts[group+"_forced"] = sum(len(x["forced"]) for x in obj.values())
        counts[group+"_skipped"] = sum(x["skipped"] for x in obj.values())
    counts["audited_sentences"] = len(audited)
    counts["audited_gaps"] = sum(len(x["skipped"]) for x in audited)
    all_data = dict(previousGrammar=read(old/"coverage.json")["rules_sha256"],
        currentGrammar=read(OUT/"coverage.json")["rules_sha256"], totals=counts,
        changes=changed, registryChanges=changes, windows=WINDOWS, chapterAudit=audited)
    (TL/"spec/CHAPTER5-DELTA.json").write_text(json.dumps(all_data,ensure_ascii=False,indent=1)+"\n",
                                              encoding="utf8", newline="\n")
    print(counts, len(changed), len(changes))


if __name__ == "__main__":
    ap = argparse.ArgumentParser(description=__doc__)
    ap.add_argument("--before", type=Path, required=True)
    ap.add_argument("--workers", type=int, choices=(1,2), default=2)
    run(ap.parse_args().before)
