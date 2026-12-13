"""Replay documentary selections through the actual Lean profile compiler.

The compact map records minimal failed pairs and the successful backgrounds
for incomplete inputs. Full diagnostics and exact odds remain in the local
replay file. Only read the first failure as a compiler diagnostic.
"""
import argparse
from collections import Counter
from hashlib import sha256
from itertools import combinations, product
import json
import os
from pathlib import Path
import subprocess

ROOT = Path(__file__).resolve().parents[2]
PROJECT = ROOT / "formal/ddf-lean"
KERNEL = ROOT / "kernel/conclusions.json"
LEAN = ROOT / "tools/research/ReadingTransfer.lean"
OUTPUT = ROOT / "build/research/reading-transfer.jsonl"
MAP = ROOT / "docs/research/library/reading-transfer.json"
MODES = ("global", "specific")
SYMBOLS = {"CreatorFavored": "C", "CommissionedAgentFavored": "A", "Tied": "T"}
ELIGIBLE = {"Linguistically Admissible", "Linguistically Constrained"}


def require(ok, message):
    if not ok:
        raise ValueError(message)


def fingerprint():
    h = sha256()
    for p in (LEAN, PROJECT / "DDF/Kernel/LogicEngine.lean", PROJECT / "DDF/Kernel/ReadingBridge.lean",
              PROJECT / "lean-toolchain", KERNEL):
        h.update(p.read_bytes().replace(b"\r\n", b"\n") + b"\0")
    return h.hexdigest()


def execute():
    OUTPUT.parent.mkdir(exist_ok=True, parents=True)
    env = dict(os.environ, TEMP=str(OUTPUT.parent), TMP=str(OUTPUT.parent))
    env.setdefault("LEAN_NUM_THREADS", "4")
    run = subprocess.run(["lake", "--no-cache", "env", "lean", "--run", str(LEAN)],
                         cwd=PROJECT, stdout=subprocess.PIPE, check=True, env=env)
    # Parse the entire batch before replacing the last local replay.
    report = analyze(run.stdout.decode("utf-8").splitlines())
    OUTPUT.write_bytes(run.stdout)
    return report


def symbol(result):
    if set(result) == {"error"} and result["error"]:
        return "-"
    require(set(result) == {"odds", "status"}, "unknown compiler reply")
    return SYMBOLS[result["status"]]


def check_mode(probes, ids, stats):
    expected = {s for n in range(1, len(ids)+1) for s in combinations(ids, n)}
    records = {tuple(x["ids"]): x for x in probes}
    require(len(records) == len(probes) and records.keys() == expected, "selection inventory changed")
    conflicts, blocked, unresolved, rows = [], [], [], []
    for selected, p in records.items():
        stats["tested"] += 1
        direct, local = symbol(p["certified"]), symbol(p["isolated"])
        require((direct == "-") == ("completed" in p), "wrong completion scope")
        if len(selected) == 2:
            stats["reversedPairs"] += 1
            require(all(p[k] == p["reverse"][k] for k in ("isolated", "certified")),
                    f"pair order changed the output {selected}")
        if direct != "-":
            stats["direct"] += 1
            require(p["certified"] == p["isolated"], "unexpected direct output difference")
        else:
            labels = "".join(map(symbol, p["completed"]))
            require(len(labels) == 8, "missing a declared background")
            stats["backgroundTests"] += len(labels)
            if "C" in labels and "A" in labels:
                stats["oppositeVerdicts"] += 1
                stats["allThreeVerdicts"] += int("T" in labels)
            require((local == "-") == (labels == "--------"), f"completion mismatch for {selected}")
            if local != "-":
                stats["restored"] += 1
                rows.append([list(selected), labels])
            else:
                stats["unavailable"] += 1
        if len(selected) == 1 and direct == "-":
            blocked.append(selected[0])
        if len(selected) == 2 and local == "-":
            conflicts.append(list(selected))
        if len(selected) == 2 and direct == "-":
            unresolved.append(list(selected))

    # Reconstruct the entire rejection table from singletons and pairs.
    # This checks both directions, including supersets of every rejection.
    pairs = [p for p in unresolved if not set(p).intersection(blocked)]
    for selected, p in records.items():
        group = set(selected)
        fail = any(set(x) <= group for x in conflicts)
        early = bool(group.intersection(blocked)) or any(set(x) <= group for x in pairs)
        require(fail == ("error" in p["isolated"]), f"non-pair interaction on {selected}")
        require(early == ("error" in p["certified"]), f"non-pair certification on {selected}")
    stats["conflictPairs"] += len(conflicts)
    stats["affectedDossiers"] += bool(conflicts)
    stats["incompleteSingletons"] += len(blocked)
    stats["directPairFailuresBeyondSingletons"] += len(pairs)
    return dict(blocked=blocked, conflicts=conflicts, restored=rows)


def analyze(lines):
    kernel = json.loads(KERNEL.read_bytes())
    inventory = {d["dossierId"]: [x["readingId"] for x in d["readingVerdicts"]
                                 if x["readingId"] and x["status"] in ELIGIBLE]
                 for d in kernel["philology"]}
    datasets, totals = {}, {m: Counter() for m in MODES}
    gains, backgrounds = Counter(), None
    for line in lines:
        d = json.loads(line)
        group = d["id"]
        require(group in inventory and group not in datasets, "dossier inventory " + group)
        ids = inventory[group]
        if backgrounds is None:
            backgrounds = d["backgrounds"]
            opts = [list(dict.fromkeys(v)) for v in zip(*backgrounds, strict=True)]
            require([len(t) for t in opts] == [2, 2, 2] and
                    backgrounds == [list(s) for s in product(*opts)], "background product")
        require(d["backgrounds"] == backgrounds, "different backgrounds")
        records = {mode: check_mode(d[mode], ids, totals[mode]) for mode in MODES}
        for a, b in zip(d["global"], d["specific"], strict=True):
            require(a["ids"] == b["ids"] and a["certified"] == b["certified"], "direct mode change")
            if "completed" in a:
                for old, new in zip(a["completed"], b["completed"], strict=True):
                    require("error" in old or symbol(old) == symbol(new), "lost or changed completion")
            if "error" in a["isolated"] and "error" not in b["isolated"]:
                gains[group] += 1
        if any(records[k]["blocked"] or records[k]["conflicts"] for k in MODES):
            datasets[group] = records
        else:
            datasets[group] = {}
    require(datasets.keys() == inventory.keys(), "missing dossiers")
    return dict(inputs=fingerprint(), dossiers=len(inventory), singletons=sum(map(len, inventory.values())),
                backgrounds=backgrounds, totals=totals, gains=gains, exceptions=datasets)


def lookup(report, group, selected, mode, data=None):
    """Predict compilation or recoverability from the checked finite exception map."""
    if data is None:
        data = json.loads(KERNEL.read_bytes())
    row = next((d for d in data["philology"] if d["dossierId"] == group), None)
    require(row is not None, "unknown dossier")
    eligible = [v["readingId"] for v in row["readingVerdicts"] if v["readingId"] and v["status"] in ELIGIBLE]
    target = set(selected)
    require(target and len(selected) == len(target) and target <= set(eligible), "need distinct eligible dossier IDs")
    entry = report["exceptions"][group].get(mode, {})
    conflict = [pair for pair in entry.get("conflicts", []) if set(pair) <= target]
    waiting = sorted(set(entry.get("blocked", [])) & target)
    result = dict(dossier=group, clauseMode=mode, readings=sorted(target),
                  direct=not waiting and not conflict, canCompile=not conflict,
                  missingDeclarationsFor=waiting, incompatiblePairs=conflict)
    if waiting and not conflict:
        labels, = [codes for ids, codes in entry["restored"] if set(ids) == target]
        names = {symbol: name for name, symbol in SYMBOLS.items()}
        result["accepted"] = [dict(background=b, status=names[s])
                              for b, s in zip(report["backgrounds"], labels, strict=True) if s != "-"]
    return result


def main():
    p = argparse.ArgumentParser(description=__doc__)
    actions = p.add_mutually_exclusive_group()
    actions.add_argument("--replay", action="store_true", help="run Lean and compare with the portable map")
    actions.add_argument("--index", action="store_true", help="run Lean and replace the portable map")
    actions.add_argument("--check", action="store_true", help="recompute from an existing local replay if present")
    p.add_argument("--case", nargs="+", help="a dossier followed by eligible reading IDs")
    p.add_argument("--mode", choices=MODES, default="global")
    args = p.parse_args()
    try:
        if args.index or args.replay:
            actual = execute()
        elif args.check and OUTPUT.exists():
            actual = analyze(OUTPUT.read_text(encoding="utf-8").splitlines())
        else:
            actual = None
        if args.index:
            MAP.write_text(json.dumps(actual, indent=2, ensure_ascii=False)+"\n", encoding="utf-8")
        report = json.loads(MAP.read_bytes())
        require(report["inputs"] == fingerprint(), "compiler map is stale, rerun --index after building Lean")
        if actual is not None:
            require(actual == report, "changed compiler output")
        if args.case:
            group, *ids = args.case
            result = lookup(report, group, ids, args.mode)
        else:
            result = {k: report[k] for k in ("dossiers", "singletons", "totals", "gains")}
            result["replayChecked"] = actual is not None
        print(json.dumps(result, indent=2))
    except (ValueError, KeyError, OSError, subprocess.CalledProcessError) as exc:
        p.error(str(exc))


if __name__ == "__main__":
    main()
