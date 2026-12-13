"""Transfer one-error interviews from the register to supplements and all legal selections."""

import argparse
import json
import sys
from itertools import combinations
from math import prod

from tools.research.robust_interviews import TEXT, common_reply, persistent, studies

sys.path.insert(0, str(TEXT / "tools"))
try:
    from completion import Coverage, legal
    from overlay_replay import check
finally:
    sys.path.pop(0)


def factor_edges(coverage, i):
    """All one-tag edges in this factor, oriented from smaller to larger selection."""
    options = coverage.options[i]
    positions = {row: j for j, row in enumerate(options)}
    keys = [k for k in coverage.keys if coverage.owner[k] == i]
    for b, right in enumerate(options):
        for tag in sorted(right):
            left = right - {tag}
            if left in positions:
                switches = {k for k in keys if coverage.value(k, left) != coverage.value(k, right)}
                yield positions[left], b, tag, switches


def connected_audit(size, edges):
    """Smallest connected set containing vertex 0 and witnessing every (claim, tag)."""
    requirements = {}
    neighbors = [0] * size
    for a, b, tag, switches in edges:
        neighbors[a] |= 1 << b
        neighbors[b] |= 1 << a
        for key in switches:
            requirements.setdefault((key, tag), []).append((1 << a) | (1 << b))

    # Any spanning tree must use each essential coordinate at least once.
    lower = len({tag for _, tag in requirements})
    obligations = sorted(requirements.values(), key=len)
    for count in range(lower, size):
        for extra in combinations(range(1, size), count):
            subset = 1 + sum(1 << j for j in extra)
            if not all(any(pair & subset == pair for pair in pairs) for pairs in obligations):
                continue
            # Give each witness an earlier neighbor for independent replay.
            order, pending, seen = [], 1, 1
            while pending:
                bit = pending & -pending
                j = bit.bit_length() - 1
                order.append(j)
                fresh = neighbors[j] & subset & ~seen
                pending = (pending ^ bit) | fresh
                seen |= fresh
            if seen == subset:
                return order
    raise ValueError("No connected audit from Raw")


def legal_design(coverage, f):
    """Reduce the all-legal question to the disjoint local factors."""
    check(type(f) is int and f >= 0, "expected a nonnegative integer fault count")
    study = coverage.study
    tags = {t: t for t in study.tags}
    check(all(t not in study.expand(row["requires"]) for t, row in study.tags.items()),
          "cyclic prerequisites")
    audit = [frozenset()]
    witnesses = {k: {} for k in study.claims}
    edge_count = 0
    for i, options in enumerate(coverage.options):
        check(not options[0], "Raw missing from factor")
        edges = list(factor_edges(coverage, i))
        edge_count += len(edges)
        for a, b, tag, switches in edges:
            for k in switches:
                if tag in witnesses[k]:
                    continue
                left, right = options[a], options[b]
                witnesses[k][tag] = dict(
                    left=sorted(left), right=sorted(right),
                    labels=[coverage.value(k, left), coverage.value(k, right)],
                    **common_reply(left, right, tags),
                )
        order = connected_audit(len(options), edges)
        audit.extend(options[j] for j in order[1:])
        chosen = set(order)
        covered = {(k, t) for a, b, t, keys in edges if a in chosen and b in chosen for k in keys}
        check(covered == {(k, t) for _, _, t, keys in edges for k in keys}, "audit misses a switch")

    check(all(legal(study, row) for row in audit), "illegal audit row")
    check(all(any(len(row ^ earlier) == 1 for earlier in audit[:i])
              for i, row in enumerate(audit) if i), "disconnected audit")
    varying = {k for k in coverage.keys if len(set(coverage.table[k].values())) > 1}
    check({k for k, w in witnesses.items() if w} == varying, "nonconstant claim lacks a witness")
    protected = sorted(k for k in varying if not any(
        len(w["leftFaults"]) <= 1 and len(w["rightFaults"]) <= 1 for w in witnesses[k].values()))
    essential = sorted({t for w in witnesses.values() for t in w})
    copies = 2 * f + 1
    return dict(legalSelections=prod(map(len, coverage.options)),
                factorSizes=list(map(len, coverage.options)), factorEdges=edge_count,
                variable=len(varying), protected=protected,
                essential=essential, omitted=sorted(tags.keys() - set(essential)),
                freshFaultBudget=f, copies=copies, jointFixed=copies * len(essential),
                separateFixed=copies * sum(map(len, witnesses.values())),
                connectedMinimum=len(audit), audit=[sorted(x) for x in audit],
                claims={k: dict(fixed=copies * len(w), witnesses=w) for k, w in witnesses.items()})


def finite_panel(coverage, extra=()):
    """One persistently unreliable tag, including all registered catalog questions."""
    rows = {p: frozenset(v["selected"]) for p, v in coverage.study.profiles.items()}
    rows.update({f"extra#{j}": frozenset(x) for j, x in enumerate(extra)})
    labels = {k: {p: coverage.value(k, row) for p, row in rows.items()} for k in coverage.keys}
    variable = {k: v for k, v in labels.items() if len(set(v.values())) > 1}
    report = persistent(rows, variable, {t: t for t in coverage.study.tags})
    return dict(rows=len(rows), variable=len(variable), edges=report["edges"],
                components=len(report["components"]), protected=report["recoverable"],
                blocked=report["blocked"])


def compare(study, f=1):
    """Use one full supplement in both modes, then compare the binary-specific design."""
    full = Coverage(study, False)
    extra = full.report()["additionalSelections"]
    result = {}
    for coverage in (full, Coverage(study, True)):
        before = finite_panel(coverage)
        after = finite_panel(coverage, extra)
        design = legal_design(coverage, f)
        check(after["variable"] == design["variable"], "incomplete local coverage")
        old = set(before["protected"]) | before["blocked"].keys()
        new = set(after["protected"]) | after["blocked"].keys()
        check(old <= new and before["blocked"].keys() <= after["blocked"].keys(),
              "old disagreements cannot disappear on extension")
        report = dict(recorded=before, fullSupplement=after, newlyVariable=sorted(new - old),
                      lostProtection=sorted(set(before["protected"]) - set(after["protected"])),
                      allLegal=design)
        if coverage.binary:
            report["binarySupplement"] = finite_panel(coverage, coverage.report()["additionalSelections"])
        result["entailment" if coverage.binary else "classification"] = report
    return result


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--study", choices=["ch4", "ch5"])
    parser.add_argument("--claim", help="return the witnesses for one claim in --study")
    parser.add_argument("--details", action="store_true", help="include audit rows and all certificates")
    parser.add_argument("--faults", type=int, default=1, help="fresh-reply budget only")
    args = parser.parse_args()
    if args.faults < 0 or (args.claim and not args.study):
        parser.error("use a nonnegative budget and specify --study with --claim")
    results = {}
    for name, study in studies():
        if args.study and name != args.study:
            continue
        if args.claim and args.claim not in study.claims:
            parser.error("unknown claim in " + name)
        reports = compare(study, args.faults)
        for report in reports.values():
            for field in ("recorded", "fullSupplement", "binarySupplement"):
                if field in report and not args.details:
                    blocked = report[field].pop("blocked")
                    if args.claim:
                        report[field]["ambiguity"] = blocked.get(args.claim)
            if not args.details:
                design = report["allLegal"]
                del design["audit"]
                claims = design.pop("claims")
                if args.claim:
                    design["claims"] = {args.claim: claims[args.claim]}
        results[name] = reports
    print(json.dumps(results, indent=2))


if __name__ == "__main__":
    main()
