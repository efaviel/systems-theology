"""Exact one-error interviews over the registered Chapter 4 and 5 TextLogic profiles."""

import argparse
import json
import sys
from functools import cache
from itertools import combinations
from pathlib import Path

ROOT = Path(__file__).resolve().parents[2]
TEXT = ROOT / "docs/research/text-to-logic"
sys.path.insert(0, str(TEXT / "tools"))
try:
    from overlay_replay import Study, check
finally:
    sys.path.pop(0)


def studies():
    bridge = json.loads((ROOT / "kernel/conclusions.json").read_bytes())["textlogic_bridge"]
    for name, filename, report in (
        ("ch4", "chapter4_eden_to_emmaus", bridge["overlay"]),
        ("ch5", "chapter5_agency_hardening_and_grace", bridge["corpus"]["agency"]),
    ):
        bundle = json.loads((TEXT / "overlays" / (filename + ".json")).read_bytes())
        study = Study(bundle, report, bridge["grammarHash"])
        for key in study.claims:
            study.replay(key)
        yield name, study


def common_reply(left, right, origins, f=1):
    """A certificate gives the yes set, with all remaining answers understood as no."""
    check(type(f) is int and f >= 0 and (left | right) <= origins.keys(), "invalid fault model")
    changed = sorted({origins[t] for t in left ^ right})
    if len(changed) > 2 * f:
        return None
    a, b = changed[:f], changed[f:]
    yes = [t for t, origin in origins.items() if t in (right if origin in a else left)]
    return dict(yes=sorted(yes), leftFaults=a, rightFaults=b)


def persistent(rows, verdicts, origins):
    """One fault per account. Repeated questions through one origin give no new votes."""
    components = {name: {name} for name in rows}
    blocked = {}
    edges = 0
    for i, j in combinations(rows, 2):
        witness = common_reply(rows[i], rows[j], origins)
        if witness is None:
            continue
        edges += 1
        group = components[i] | components[j]
        for name in group:
            components[name] = group
        for key, labels in verdicts.items():
            if labels[i] != labels[j] and key not in blocked:
                blocked[key] = dict(profiles=[i, j], labels=[labels[i], labels[j]], **witness)
    clusters = sorted({tuple(sorted(c)) for c in components.values()}, key=lambda c: (-len(c), c))
    return dict(originCount=len(set(origins.values())), edges=edges, components=clusters,
                recoverable=sorted(verdicts.keys() - blocked.keys()), blocked=blocked)


def fixed_plan(rows):
    """Shortest multiset of fresh questions covering every profile difference three times."""
    diffs = {a ^ b for a, b in combinations(rows.values(), 2)}
    check(frozenset() not in diffs, "duplicate answer rows")
    cuts = sorted((e for e in diffs if not any(c < e for c in diffs)),
                  key=lambda e: (len(e), sorted(e)))

    @cache
    def solve(needed):
        if not any(needed):
            return ()
        edge = cuts[next(i for i, n in enumerate(needed) if n)]
        # Some occurrence in any completion must hit this still-deficient edge.
        return min(((t,) + solve(tuple(max(0, n - (t in c)) for c, n in zip(cuts, needed)))
                    for t in sorted(edge)), key=len)

    result = solve((3,) * len(cuts))
    check(all(sum(t in e for t in result) >= 3 for e in diffs), "invalid fixed plan")
    return result


def pack_rivals(rows):
    """Find disjoint rival sets greedily. Any packing certifies a lower bound."""
    packed = []
    for i, row in enumerate(rows):
        used = set()
        rivals = 0
        for j in sorted(range(len(rows)), key=lambda k: len(row ^ rows[k])):
            if i != j and not used.intersection(row ^ rows[j]):
                used.update(row ^ rows[j])
                rivals |= 1 << j
        packed.append(rivals)
    return packed


def adaptive_plan(rows, upper):
    """Minimax tree. State bitsets hold profiles with zero and one mismatch so far."""
    names, selections = list(rows), list(rows.values())
    n = len(names)
    check(n > 0 and len(set(selections)) == n, "expected distinct answer rows")
    columns = {}
    for tag in sorted(set().union(*selections)):
        column = sum(1 << i for i, s in enumerate(selections) if tag in s)
        columns.setdefault(column, tag)
    packed = pack_rivals(selections)

    @cache
    def solve(clean, spent, remaining):
        live = clean | spent
        if live.bit_count() == 1:
            return {"profile": names[live.bit_length() - 1]}
        if remaining == 0:
            return None
        # Follow the truthful continuation of each possible profile. Every
        # disjoint rival needs one hit per remaining error plus one more hit.
        # A clean anchor can also spend its own error on the final question.
        while live:
            bit = live & -live
            live -= bit
            rivals = packed[bit.bit_length() - 1]
            cost = 2 * (rivals & clean).bit_count() + (rivals & spent).bit_count()
            if cost + bool(bit & clean) > remaining:
                return None

        choices = []
        for column, tag in columns.items():
            yes, no = clean & column, clean & ~column
            branches = ((yes, (spent & column) | no), (no, (spent & ~column) | yes))
            if (clean, spent) in branches:
                continue
            # Weight affects ordering only. Try the harder reply first.
            weights = [remaining * c.bit_count() + s.bit_count() for c, s in branches]
            choices.append((max(weights), tag, weights[1] > weights[0], branches))
        for _, tag, reverse, branches in sorted(choices):
            node = {"ask": tag}
            for k in ((1, 0) if reverse else (0, 1)):
                child = solve(*branches[k], remaining - 1)
                if child is None:
                    break
                node[("yes", "no")[k]] = child
            else:
                return node
        return None

    anchor = max(range(n), key=lambda i: packed[i].bit_count())
    rivals = [names[j] for j in range(n) if packed[anchor] & (1 << j)]
    bound = 2 * len(rivals) + 1 if rivals else 0
    for depth in range(bound, upper + 1):
        tree = solve((1 << n) - 1, 0, depth)
        if tree is not None:
            verify_tree(rows, tree, depth)
            return dict(depth=depth, anchor=names[anchor], rivals=rivals, lowerBound=bound, tree=tree)
    raise ValueError("No tree found within the supplied upper bound")


def verify_tree(rows, tree, depth):
    """Replay every profile truthfully and with each possible single flipped reply."""
    for profile, chosen in rows.items():
        for flip in range(-1, depth):
            node = tree
            for step in range(depth):
                if "profile" in node:
                    break
                yes = (node["ask"] in chosen) != (step == flip)
                node = node["yes" if yes else "no"]
            check(node.get("profile") == profile, f"bad adaptive leaf for {profile} at flip {flip}")


def analyze(study, show_tree=False, claim=None):
    rows = {k: frozenset(p["selected"]) for k, p in study.profiles.items()}
    verdicts = {k: {p["profile"]: p["classification"] for p in v["profiles"]}
                for k, v in study.results.items()}
    vectors = {tuple(v[p] for v in verdicts.values()) for p in rows}
    check(len(vectors) == len(rows), "full vectors no longer identify profiles")
    variable = {k: v for k, v in verdicts.items() if len(set(v.values())) > 1}
    fixed = fixed_plan(rows)
    adaptive = adaptive_plan(rows, len(fixed))
    if not show_tree:
        del adaptive["tree"]
    result = dict(profiles=len(rows), classifications=len(verdicts), variable=len(variable),
                  fixedSize=len(fixed), fixed=fixed, adaptive=adaptive)
    for field in ("tag", "interventionKind"):
        origins = {t: t if field == "tag" else d[field] for t, d in study.tags.items()}
        report = persistent(rows, variable, origins)
        blocked = report.pop("blocked")
        if claim:
            report["ambiguity"] = blocked.get(claim)
        result[field] = report
    local = {}
    for k, labels in variable.items():
        tags = study.results[k]["tagOrder"]
        projected = {p: r.intersection(tags) for p, r in rows.items()}
        local.update(persistent(projected, {k: labels}, {t: t for t in tags})["blocked"])
    result["projectedRecoverable"] = sorted(variable.keys() - local.keys())
    if claim:
        result["claim"] = dict(id=claim, variable=claim in variable,
                               tags=study.results[claim]["tagOrder"], ambiguity=local.get(claim))
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", choices=["ch4", "ch5"])
    parser.add_argument("--tree", action="store_true", help="include the checked one-error tree")
    parser.add_argument("--claim", help="show ambiguity witnesses for this claim in --study")
    args = parser.parse_args()
    if args.claim and not args.study:
        parser.error("--claim needs --study")
    reports = {}
    for name, study in studies():
        if args.study and name != args.study:
            continue
        if args.claim and args.claim not in study.claims:
            parser.error(f"unknown {name} claim: {args.claim}")
        reports[name] = analyze(study, args.tree, args.claim)
    print(json.dumps(reports, indent=2))


if __name__ == "__main__":
    main()
