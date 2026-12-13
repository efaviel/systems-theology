"""Find actual shared theorem references and minimum sets spanning all primary areas."""
import argparse
from collections import defaultdict
from math import comb
import csv
import json

if __package__:
    from . import proofs
else:
    import proofs

CATALOG = "DDF.Reality.TypedBridgeConstitution.ConstraintTransfer.catalogOk_of_bool"


def minimum(masks, fields):
    """Subset DP, with an optimum, its multiplicity and all compulsory members."""
    full = (1 << fields) - 1
    dp = {0: (0, 1, (), frozenset())}
    for name, mask in masks.items():
        for covered, (cost, count, sample, forced) in list(dp.items()):
            new = covered | mask
            if new == covered:
                continue
            prev, ways, old, common = dp.get(new, (fields + 1, 0, (), frozenset()))
            if cost + 1 < prev:
                dp[new] = (cost + 1, count, sample + (name,), forced | {name})
            elif cost + 1 == prev:
                dp[new] = (prev, ways + count, old, common & (forced | {name}))
    return dp.get(full)


def counts(masks, fields, upto):
    """Independent inclusion-exclusion over missing fields at each cardinality."""
    N = 1 << fields
    subsets = [0]*N
    for mask in masks.values():
        subsets[mask] += 1
    for i in range(fields):
        bit = 1 << i
        for m in range(N):
            if m & bit:
                subsets[m] += subsets[m ^ bit]
    return [sum((-1)**(fields-m.bit_count()) * comb(size, k) for m, size in enumerate(subsets))
            for k in range(upto + 1)]


def solve(masks, fields):
    answer = minimum(masks, fields)
    if not answer:
        return None
    cost, count, sample, forced = answer
    check = counts(masks, fields, cost)
    if check != [0]*cost + [count]:
        raise ArithmeticError("The two counts disagree")
    return dict(candidates=len(masks), minimum=cost, optimalSets=count, example=list(sample),
                compulsory=sorted(forced), inclusionExclusion=check)


def trace(db):
    registered = dict(db.execute("SELECT id,code FROM registered ORDER BY code"))
    nodes = {i: (name, module, line) for i, name, module, line in db.execute(
        "SELECT id,name,module,first FROM decl WHERE kind='theorem'")}
    deps = defaultdict(list)
    for x, y in db.execute("SELECT src,dst FROM reference WHERE context='term' ORDER BY src,dst"):
        if x in nodes and y in nodes and y not in registered:
            deps[x].append(y)
    # Store one shortest route for each conclusion and target. Multiple
    # paths through the same lemma do not count as independent uses.
    paths = defaultdict(dict)
    for src, code in registered.items():
        route = {target: "" for target in deps[src]}
        for middle in deps[src]:
            for target in deps[middle]:
                route.setdefault(target, nodes[middle][0])
        for target, middle in route.items():
            name, mod, first = nodes[target]
            if first and not name.startswith("_private"):
                paths[name][code] = (middle, mod, first)
    return paths


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    action = parser.add_mutually_exclusive_group()
    action.add_argument("--index", action="store_true", help="Update the portable reference list")
    action.add_argument("--check", action="store_true", help="Check the portable list against Lean")
    args = parser.parse_args()
    db = proofs.connect()
    paths = trace(db)
    db.close()
    kernel = json.loads(proofs.KERNEL.read_text(encoding="utf-8"))
    area = {r["id"]: r["domainCode"] for r in kernel["conclusions"]}
    fields = sorted(set(area.values()))
    masks = {}
    with (proofs.OUT / "reuse.csv").open("w", encoding="utf-8", newline="") as stream:
        writer = csv.writer(stream)
        writer.writerow(["lemma", "area", "conclusion", "intermediate", "module", "line"])
        for name in sorted(paths):
            locations = paths[name]
            codes = {area[key] for key in locations}
            if len(codes) < 2:
                continue
            masks[name] = sum(1 << fields.index(code) for code in codes)
            for key, (middle, mod, first) in locations.items():
                writer.writerow([name, area[key], key, middle, mod, first])
    n = len(fields)
    result = dict(fields=fields, all=solve(masks, n),
                  withoutCatalog=solve({k: v for k, v in masks.items() if k != CATALOG}, n))
    portable = proofs.ROOT / "docs/research/library/reuse.json"
    lines = []
    for name in masks:
        _, mod, line = next(iter(paths[name].values()))
        users = {key: record[0] for key, record in paths[name].items()}
        lines.append(json.dumps([name, mod, line, users], ensure_ascii=False))
    bundle = "[\n" + ",\n".join(lines) + "\n]\n"
    if args.index:
        portable.write_text(bundle, encoding="utf-8", newline="\n")
    if args.check and portable.read_text(encoding="utf-8") != bundle:
        raise SystemExit("Stale portable graph. Run reuse.py --index and library.py index")
    text = json.dumps(result, indent=2)
    (proofs.OUT / "reuse.json").write_text(text + "\n", encoding="utf-8")
    print(text)


if __name__ == "__main__":
    main()
