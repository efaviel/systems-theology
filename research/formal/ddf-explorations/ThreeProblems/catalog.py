"""Find combinatorics research by subject, artifact kind and Lean import path."""

import argparse
import gzip
import json
import re
import subprocess
import sys
from collections import Counter
from graphlib import TopologicalSorter
from pathlib import Path


ROOT = Path(__file__).resolve().parent
LEAN = ROOT.parents[1] / "ddf-lean"
PRODUCTION = LEAN / "DDF/UnifiedReality/CombinatoricsAndGraphs"
PACKAGES = {"KemenyAscent": "kemeny", "FranklFourSets": "frankl", "CausalDeckLimits": "decks"}
AREAS = [*PACKAGES.values(), "shared"]
KINDS = ["lean", "paper", "note", "script", "code", "data"]
IMPORT = re.compile(r"^\s*(?:public\s+)?import\s+([\w.]+)", re.MULTILINE)


def subject(path):
    folder, name = path.parts[0], path.name
    if folder == "Core":
        key = name.split(".")[0]
        if key in {"Head", "Preserve", "SmallBudget", "SmallCodes", "SmallTransfer",
                   "FiniteMedian", "Kemeny"}:
            return "kemeny"
        if key in {"CheckFC", "ClawCertificate", "ClawRoot", "CommonCube", "CommonLift",
                   "DenseMatching", "Density", "FCBranch", "K35", "K44", "LightPeeling",
                   "LinearTriples", "PairDegree", "PairRectangle", "PairRectangles",
                   "Quarter", "SmallWeights", "TripleConcentration"}:
            return "frankl"
        return "decks"
    if folder == "Predictions":
        return {"FranklWeights.txt": "frankl", "PosetOrbit.txt": "decks",
                "Checks.txt": "shared", "Verdicts.txt": "shared"}.get(name, "kemeny")
    if (folder.startswith("FC") or name == "VerifyFrankl.ps1"
            or path.as_posix() == "DeckAll/FCClawStructure.tex"
            or (folder == "DeckGraphs" and name.startswith(("LongPath", "SignedCone")))):
        return "frankl"
    if name == "CompactN9.lean" or folder.startswith(("Deck", "Fast")):
        return "decks"
    if len(path.parts) == 1:
        return "shared"
    if folder.startswith("K"):
        return "kemeny"
    raise ValueError(f"Unknown research area for {path}")


def artifact(path):
    if path.as_posix() in {"Predictions/Checks.txt", "Predictions/Replay.txt"}:
        return "code"
    if path.name.startswith("Weights") and path.suffix == ".txt":
        return "data"
    if path.suffix in {".json", ".jsonl", ".dat", ".gz"}:
        return "data"
    if path.suffix in {".go", ".py", ".cpp", ".h", ".hpp"}:
        return "code"
    return {".md": "note", ".txt": "note", ".tex": "paper", ".ps1": "script",
            ".lean": "lean"}[path.suffix]


def inventory():
    # Include new research before staging and leave out ignored caches and deleted files.
    files = subprocess.check_output(
        ["git", "ls-files", "-z", "--cached", "--others", "--exclude-standard", "--", "."],
        cwd=ROOT,
    ).decode("utf-8").split("\0")
    for name in sorted(set(files) - {"", ".gitignore"}):
        if (ROOT / name).is_file():
            yield Path(name)


def paired_sources():
    pairs = {}
    for package, area in PACKAGES.items():
        base = PRODUCTION / package
        for source in base.rglob("*.lean"):
            relative = source.relative_to(base)
            # Some theorems live exclusively in the main library.
            if relative.as_posix() in {"FiveCardReversal.lean", "KSearch/SharpMoves.lean", "RepeatedReports.lean", "FCProjection/PairDegree.lean"}:
                continue
            if subject(relative) != area or relative in pairs:
                raise ValueError(f"Ambiguous production counterpart for {relative}")
            pairs[relative] = f"../../ddf-lean/{source.relative_to(LEAN).as_posix()}"
    return pairs


def catalog():
    pairs = paired_sources()
    graph = {}
    entries = []
    for path in inventory():
        row = dict(path=path.as_posix(), area=subject(path), kind=artifact(path))
        if path.suffix == ".lean":
            module = ".".join(path.with_suffix("").parts)
            text = (ROOT / path).read_text(encoding="utf-8-sig")
            graph[module] = IMPORT.findall(text)
            if path in pairs:
                row["production"] = pairs.pop(path)
        entries.append(row)
    if pairs:
        raise ValueError(f"Missing exploration counterpart for {next(iter(pairs))}")
    return entries, graph


def check_frankl():
    # Compare families as sets of masks. The archive also holds two 21-block cases.
    targets = []
    for name in ("priority", "degreeSeven", "twentyA", "twentyB"):
        with gzip.open(ROOT / f"FCPositive/{name}.json.gz", "rt", encoding="utf-8") as stream:
            targets.extend(tuple(sorted(r["masks"])) for r in json.load(stream))
    if Counter(map(len, targets)) != {20: 75, 21: 2} or len(set(targets)) != len(targets):
        raise ValueError("Unexpected FCPositive archive subjects")
    twenty = Counter(row for row in targets if len(row) == 20)
    for base in (ROOT, PRODUCTION / "FranklFourSets"):
        path = base / "FCPositive/Subjects.lean"
        rows = re.findall(r"^\s*⟨\[([\d, ]+)\],", path.read_text(encoding="utf-8-sig"), re.M)
        if Counter(tuple(sorted(map(int, r.split(",")))) for r in rows) != twenty:
            raise ValueError(f"Archived 20-block families differ from {path}")

    with gzip.open(ROOT / "FCAnchors/Witnesses.json.gz", "rt", encoding="utf-8") as stream:
        witnesses = json.load(stream)
    expected = [[9, *r["weights"], len(r["masks"]), *r["masks"]] for r in witnesses]
    lines = (ROOT / "FCAnchors/Weights9.txt").read_text(encoding="ascii").splitlines()
    if [list(map(int, line.split())) for line in lines] != expected:
        raise ValueError("FCAnchors/Weights9.txt differs from the witness catalogue")
    print(f"Matched {len(twenty)} archive subjects to both Lean lists and {len(lines)} anchor weights.")


def check_deck_ranges(graph):
    # Check only the ranges declared in the source, without evaluating test8 or test9.
    for size, stop in ((8, 16999), (9, 183231)):
        start = 0
        imports = graph[f"Core.FiveChecked{size}"]
        for module in imports:
            path = ROOT / (module.replace(".", "/") + ".lean")
            text = path.read_text(encoding="utf-8-sig")
            name = path.stem.removeprefix("FivePart")
            span = re.search(rf"^theorem rows{name} : Span \(fun i => test{size} i = true\) "
                             r"(\d+) (\d+) :=", text, re.M)
            if not span or int(span[1]) != start or int(span[2]) <= start:
                raise ValueError(f"Expected a batch starting at row {start} in {path}")
            start = int(span[2])
        if start != stop:
            raise ValueError(f"Expected {stop} rows for test{size}, found {start}")
        print(f"Found {len(imports)} contiguous declared batches for test{size} covering {stop} rows.")


def check(entries, graph):
    for module, imports in graph.items():
        for dep in imports:
            top = dep.split(".")[0]
            if top == "DDF":
                target = dep
                if not (LEAN / (target.replace(".", "/") + ".lean")).is_file():
                    raise ValueError(f"{module} imports missing {target}")
            elif top not in {"Mathlib", "Lean", "Init", "Std", "Batteries", "Aesop"}:
                if dep not in graph:
                    raise ValueError(f"{module} imports missing {dep}")
    TopologicalSorter(graph).prepare()
    for row in entries:
        path = ROOT / row["path"]
        if path.suffix == ".md":
            for link in re.findall(r"\]\(([^)]+)\)", path.read_text(encoding="utf-8-sig")):
                target = link.split("#")[0]
                if target and "://" not in target and not (path.parent / target).exists():
                    raise ValueError(f"{row['path']} links to missing {target}")

    check_frankl()
    check_deck_ranges(graph)
    print(f"Checked {len(graph)} Lean import lists and Markdown file links. No Lean compilation.")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("query", nargs="?", help="case-insensitive local path fragment")
    parser.add_argument("--area", choices=AREAS)
    parser.add_argument("--kind", choices=KINDS)
    parser.add_argument("--paired", action="store_true", help="show paths with production counterparts")
    parser.add_argument("--uses", metavar="MODULE", help="show direct importers of a local Lean module")
    mode = parser.add_mutually_exclusive_group()
    mode.add_argument("--json", action="store_true", help="emit matching records as a JSON array")
    mode.add_argument("--check", action="store_true", help="check the full inventory, then show results")
    mode.add_argument("--check-decks", action="store_true",
                      help="also count full five-decks and regenerate both rank tables for comparison (Clang++)")
    args = parser.parse_args()
    rows, graph = catalog()
    if args.check or args.check_decks:
        check(rows, graph)
    if args.check_decks:
        sys.stdout.flush()
        for script in (["FiveDeckAudit.py"], ["DeckFiveTables.py", "--verify"]):
            subprocess.run([sys.executable, "-I", "-B", *script], cwd=ROOT / "Core", check=True)
    if args.uses and args.uses not in graph:
        parser.error(f"Unknown local Lean module {args.uses}")
    if args.uses:
        consumers = {m.replace(".", "/") + ".lean" for m, deps in graph.items() if args.uses in deps}
        rows = [r for r in rows if r["path"] in consumers]
    if args.query:
        rows = [r for r in rows if args.query.casefold() in r["path"].casefold()]
    if args.paired:
        rows = [r for r in rows if "production" in r]
    for key in ("area", "kind"):
        if value := getattr(args, key):
            rows = [r for r in rows if r[key] == value]
    if args.json:
        print(json.dumps(rows, indent=2))
    elif any([args.query, args.uses, args.paired, args.area, args.kind]):
        for row in rows:
            destination = row.get("production")
            suffix = f" -> {destination}" if destination else ""
            print(f"{row['area']:7} {row['kind']:7} {row['path']}{suffix}")
    else:
        columns = [*KINDS, "paired"]
        print("area    " + "".join(f"{k:>8}" for k in columns))
        for area in AREAS:
            subset = [r for r in rows if r["area"] == area]
            counts = Counter(r["kind"] for r in subset)
            counts["paired"] = sum("production" in r for r in subset)
            print(f"{area:8}" + "".join(f"{counts[k]:8}" for k in columns))
        print(f"{len(rows)} files. Paired is a subset of Lean files with matching production paths.")


if __name__ == "__main__":
    main()
