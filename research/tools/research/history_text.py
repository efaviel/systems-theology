"""Recover the actual local word coverage of timeline citations. Run with -B."""
from __future__ import annotations

import argparse
from collections import Counter
from hashlib import sha256
import json
from pathlib import Path
import runpy

if __package__:
    from . import chronology as c
else:
    import chronology as c

TL = c.ROOT / "docs/research/text-to-logic"
SOURCE = TL / "pipeline/source_registry.py"
REPLAY = TL / "out/reason/history"
PARTS = TL / "out/reason/history-sections"
LIST = c.OUT / "history-passages.tsv"
LIST_PARTS = c.OUT / "history-sections.tsv"
LEDGER = c.DIR / "verses.json"
REPORT = c.DIR / "replay.json"


def recover():
    """Use the same English numbering and edition offsets as the main pipeline."""
    registry = runpy.run_path(str(SOURCE))
    lengths, offsets = registry["mapping"](TL / "out/eng.vrs")
    corpus = TL / "corpus"
    manifest = json.loads((corpus / "manifest.json").read_bytes())
    refs = sorted({ref for e in c.read_cases() for ref in e["refs"]})
    entries = {}
    for lang, books in (("hbo", registry["OT"]), ("grc", registry["NT"])):
        paths = sorted((corpus / lang).glob("*.tlr"))
        for title, path in zip(books.split("|"), paths, strict=True):
            raw = path.read_bytes()
            digest = sha256(raw).hexdigest()
            if digest != manifest["languages"][lang]["books"][path.stem]["sha256"]:
                raise ValueError("Corpus drift in " + path.stem)
            tokens = Counter()
            codes = set()
            for line in raw.decode("utf8").splitlines():
                if "\tw\t" not in line:
                    continue
                code, verse = line.split("\tref=", 1)[1].split("!", 1)[0].split()
                codes.add(code)
                tokens[tuple(map(int, verse.split(":")))] += 1
            code, = codes
            for ref in refs:
                if next(c.spans(ref))[0] != title:
                    continue
                requested, mapped, gaps = [], {}, []
                for book, (start, v), (end, last) in c.spans(ref):
                    if book != title:
                        raise ValueError("Split this citation " + ref)
                    for ch in range(start, end+1):
                        first = (v or 1) if ch == start else 1
                        total = lengths[code, ch]
                        final = last if ch == end and last != 999 else total
                        if not 1 <= first <= final <= total:
                            raise ValueError(f"Outside English verse numbering {ref} ({total})")
                        for number in range(first, final+1):
                            requested.append((ch, number))
                            z = offsets.get((code, ch, number), (ch, number)) if lang == "hbo" else (ch, number)
                            if (code, ch, number) == ("ACT", 19, 41):
                                z = (19, 40)
                            if tokens[z]:
                                mapped[z] = tokens[z]
                            else:
                                gaps.append(f"{ch}:{number}")
                rows = registry["compact"](list(mapped))
                entries[ref] = dict(file=path.relative_to(corpus).as_posix(), code=code,
                                    verses=len(set(requested)), rows=rows, gaps=gaps, words=sum(mapped.values()))
    if {ref for ref in refs if ref not in entries and not next(c.spans(ref))[0].endswith("Maccabees")}:
        raise ValueError("A book is missing from the primary corpus")
    return entries


def table(entries, sections=False):
    lines = ["#number\tid\tpassage\tblocks\tomitted\tmissing"]
    for i, (ref, e) in enumerate(sorted(entries.items()), 1):
        if sections:
            # Preserve the result of the single-window trial separately. Splitting
            # a chapter changes which inferences can be tested.
            if ref not in ("Ezra 7", "Mark 13:1-37", "Numbers 13-14"):
                continue
            spans = []
            for row in e["rows"]:
                ch, vs = row.split(":")
                a, _, b = vs.partition("-")
                for start in range(int(a), int(b or a)+1, 8):
                    end = min(start+7, int(b or a))
                    text = str(start) if start == end else f"{start}-{end}"
                    spans.append(e["file"] + "|" + e["code"] + " " + ch + ":" + text)
            lines.append("\t".join([str(i), "atlas." + str(i), ref, ";".join(spans), "-", "-"]))
            continue
        if e["rows"]:
            lines.append("\t".join([str(i), "atlas." + str(i), ref, e["file"] + "|" + e["code"] + " " +
                                   ",".join(e["rows"]), "-", ",".join(e["gaps"]) or "-"]))
    return "\n".join(lines) + "\n"


def render(entries):
    return "{\n" + ",\n".join("  " + json.dumps(k) + ": " + json.dumps(v, ensure_ascii=False)
                               for k, v in sorted(entries.items())) + "\n}\n"


def review(directory, entries, parts):
    """Check each report against its task, input hash, requested ranges and solver output."""
    data = json.loads((directory / "summary.json").read_bytes())
    by_id = {item["name"]: item for item in data["runs"]}
    checked = {}
    grammar = json.loads((TL / "out/coverage.json").read_bytes())["rules_sha256"]
    exe = sha256((TL / "lean/.lake/build/bin/textlogic.exe").read_bytes()).hexdigest()
    if len(by_id) != len(data["runs"]):
        raise ValueError("Duplicate reading")
    for line in table(entries, parts).splitlines()[1:]:
        num, _, ref, blocks, _, _ = line.split("\t")
        rows, support, stronger, outcomes = [], [], [], Counter()
        for j, block in enumerate(blocks.split(";"), 1):
            key = f"{int(num):04d}-{j}"
            run = by_id.pop(key)
            folder = directory / key
            file, cited = block.split("|")
            code, ranges = cited.split()
            if file not in checked:
                checked[file] = sha256((TL / "corpus" / file).read_bytes()).hexdigest()
            inputs = dict(file=file, refs=[code+" "+r for r in ranges.split(",")],
                          grammar=grammar, exe=exe, corpus=checked[file])
            if inputs != run["key"] or run != json.loads((folder / "run.json").read_bytes()):
                raise ValueError("Stale run " + key)
            if run["status"] == "budgetExceeded" and not parts:
                break
            if run["status"] != "read" or run["missing"]:
                raise ValueError("Unresolved window " + key)
            for name, digest in run["hashes"].items():
                if sha256((folder/name).read_bytes()).hexdigest() != digest:
                    raise ValueError(f"Changed {key} {name}")
            report = json.loads((folder / "report.json").read_bytes())
            rows.append(run)
            if report["conflict"]:
                support.extend(x["label"] for x in report["conflict"]["support"])
            solver = json.loads((folder / "z3.json").read_bytes())
            if not solver or solver[0]["z3"] != ("sat" if run["consistent"] else "unsat"):
                raise ValueError("Unconfirmed consistency " + key)
            for answer in solver:
                if answer["outcome"] not in ("agree", "stronger") or answer["z3"] not in ("sat", "unsat"):
                    raise ValueError("Unresolved solver result " + key)
                outcomes[answer["outcome"]] += 1
                if answer["outcome"] == "stronger":
                    stronger.append(answer["what"])
        if rows:
            yield ref, dict(windows=len(rows), scope="sections" if parts else "whole",
                            sentences=sum(x["sentences"] for x in rows),
                            skipped=sum(x["skipped"] for x in rows), conflicts=support,
                            queries=sum(outcomes.values()), stronger=stronger)
    if by_id:
        raise ValueError("Unexpected reading")


def collect(entries):
    whole = dict(review(REPLAY, entries, False))
    pieces = dict(review(PARTS, entries, True))
    for ref, row in pieces.items():
        whole.setdefault(ref, row)
    if whole.keys() != entries.keys():
        raise ValueError("A full reading or its shorter windows are missing")
    print("Reading scopes", Counter(x["scope"] for x in whole.values()))
    print("Solver queries", sum(x["queries"] for x in whole.values()))
    print("Conflicts", [ref for ref, x in whole.items() if x["conflicts"]])
    return render(whole)


if __name__ == "__main__":
    cli = argparse.ArgumentParser(description=__doc__)
    cli.add_argument("--check", action="store_true")
    cli.add_argument("--reports", action="store_true", help="Also verify local TextLogic and Z3 runs")
    args = cli.parse_args()
    entries = recover()
    content = render(entries)
    if args.check:
        if LEDGER.read_text(encoding="utf8") != content:
            raise ValueError("Timeline citation ledger needs regeneration")
    else:
        LEDGER.write_text(content, encoding="utf8", newline="\n")
        c.OUT.mkdir(exist_ok=True, parents=True)
        LIST.write_text(table(entries), encoding="utf8", newline="\n")
        LIST_PARTS.write_text(table(entries, True), encoding="utf8", newline="\n")
    if args.reports:
        report = collect(entries)
        if args.check:
            if REPORT.read_text(encoding="utf8") != report:
                raise ValueError("Timeline report needs regeneration")
        else:
            REPORT.write_text(report, encoding="utf8", newline="\n")
    print(len(entries), "distinct references in the 66-book corpus")
    print({r: d["gaps"] for r, d in entries.items() if d["gaps"]})
