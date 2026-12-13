"""Exact binary interview design over the finite set of recorded profiles."""
from functools import cache
from itertools import combinations

from overlay_replay import check, minimal, powerset


def sort_key(tags):
    return len(tags), sorted(tags)


def minimum_checklists(cuts):
    """Every checklist must hit a shortest outstanding cut, then cover the rest."""
    @cache
    def solve(edges):
        if not edges:
            return {frozenset()}
        options = set()
        for tag in min(edges, key=sort_key):
            remaining = frozenset(edge for edge in edges if tag not in edge)
            options.update(chosen | {tag} for chosen in solve(remaining))
        size = min(map(len, options))
        return {s for s in options if len(s) == size}

    return solve(frozenset(cuts))


def optimal_tree(rows, labels, tags):
    """Minimize the maximum number of remaining questions. Each state is a bitset."""
    columns = {t: sum(1 << i for i, chosen in enumerate(rows) if t in chosen) for t in tags}
    groups = {y: sum(1 << i for i, label in enumerate(labels) if label == y) for y in set(labels)}

    @cache
    def solve(state):
        for y, group in groups.items():
            if state & group == state:
                return 0, {"outcome": y}
        best = None
        for t, column in columns.items():
            yes, no = state & column, state & ~column
            if not yes or not no:
                continue
            d1, left = solve(yes)
            d2, right = solve(no)
            cost = 1 + max(d1, d2)
            if best is None or cost < best[0]:
                best = cost, {"ask": t, "yes": left, "no": right}
        check(best is not None, "indistinguishable rows in decision tree")
        return best

    return solve((1 << len(rows)) - 1)


def verify(rows, labels, tags, differences, fixed, depth, tree):
    """Check upper bounds against every row and rule out strictly cheaper plans."""
    size = len(next(iter(fixed)))
    for chosen in fixed:
        check(len(chosen) == size and chosen <= set(tags) and all(chosen & e for e in differences),
              "invalid checklist")
    # Exhaustively check both completeness at k and impossibility at k-1.
    # Every singleton cut is mandatory. Any smaller solution could be padded.
    required = frozenset().union(*(e for e in differences if len(e) == 1))
    remaining = [e for e in differences if not e & required]
    for k in range(max(size - 1, len(required)), size + 1):
        extras = combinations(sorted(set(tags) - required), k - len(required))
        valid = {required.union(extra) for extra in extras if all(e.intersection(extra) for e in remaining)}
        check(valid == (fixed if k == size else set()), "incomplete or nonoptimal checklists")

    for chosen, label in zip(rows, labels):
        node = tree
        used = set()
        while "ask" in node:
            tag = node["ask"]
            check(tag in tags and tag not in used, "invalid tree question")
            used.add(tag)
            node = node["yes" if tag in chosen else "no"]
        check(node["outcome"] == label and len(used) <= depth, "tree prediction or depth")

    @cache
    def feasible(ids, budget):
        distinct = len({labels[i] for i in ids})
        if distinct == 1:
            return True
        if distinct > 2 ** budget:
            return False
        for t in tags:
            yes = frozenset(i for i in ids if t in rows[i])
            if yes and yes != ids and feasible(yes, budget - 1) and feasible(ids - yes, budget - 1):
                return True
        return False

    check(depth == 0 or not feasible(frozenset(range(len(rows))), depth - 1), "shallower tree exists")


def design(selections, answers, tags):
    """Each profile gives a selected tag set and a hashable target vector."""
    names = list(selections)
    check(bool(names) and selections.keys() == answers.keys(), "profile/target mismatch")
    tags = sorted(set(tags))
    rows = [frozenset(selections[p]).intersection(tags) for p in names]
    vectors = list(dict.fromkeys(answers.values()))
    labels = [vectors.index(answers[p]) for p in names]
    pairs = {}
    for i, j in combinations(range(len(names)), 2):
        if labels[i] != labels[j]:
            pairs.setdefault(rows[i] ^ rows[j], [names[i], names[j]])
    result = dict(questions=tags, outcomeVectors=vectors, profileOutcomes=dict(zip(names, labels)))
    if frozenset() in pairs:
        result["indistinguishableProfiles"] = pairs[frozenset()]
        return result
    cuts = sorted(minimal(pairs), key=sort_key)
    fixed = minimum_checklists(cuts)
    depth, tree = optimal_tree(rows, labels, tags)
    verify(rows, labels, tags, pairs, fixed, depth, tree)
    result.update(cuts=[dict(tags=sorted(edge), profiles=pairs[edge]) for edge in cuts],
                  fixedSize=len(next(iter(fixed))), fixedSets=sorted(map(sorted, fixed)),
                  worstCaseDepth=depth, tree=tree)
    return result


def predict(study, key, chosen, binary):
    """Evaluate a new legal profile by testing the expanded support routes."""
    result = study.results[key]
    s = chosen.intersection(result["tagOrder"])
    routes = [frozenset(r) for r in result["minimalSupports"]]
    follows = any(r <= s for r in routes)
    if binary:
        return follows
    if frozenset() in routes:
        return "rawEntailed"
    if s in routes:
        return "minimalSupport"
    if follows:
        return "conditionallyEntailed"
    if any(not any(pair <= s | r for pair in study.exclusions) for r in routes):
        return "underdetermined"
    return "refuted"


def separating_selections(study, keys, answers, binary):
    """Find smallest new legal selections splitting observationally equal claims."""
    for i, j in combinations(range(len(keys)), 2):
        if any(v[i] != v[j] for v in answers.values()):
            continue
        pair = (keys[i], keys[j])
        tags = set().union(*(study.results[k]["tagOrder"] for k in pair))
        # Removing every unrelated tag preserves the two projections. Retain
        # prerequisites even if a blocker requires a tag outside the projections.
        closures = {t: study.expand([t]) for t in tags}
        candidates = set()
        for s in powerset(sorted(tags)):
            closed = frozenset().union(*(closures[t] for t in s))
            if not any(e <= closed for e in study.exclusions):
                candidates.add(closed)
        for s in sorted(candidates, key=sort_key):
            values = [predict(study, k, s, binary) for k in pair]
            if values[0] != values[1]:
                yield dict(claims=pair, selected=sorted(s), predictions=values)
                break


def interview(study, keys, *, binary=False, catalog=False, allow=None):
    check(keys and len(keys) == len(set(keys)), "choose distinct claim IDs")
    for key in keys:
        study.replay(key)
    selections = {p: frozenset(row["selected"]) for p, row in study.profiles.items()}
    answers = {p: tuple(predict(study, k, s, binary) for k in keys) for p, s in selections.items()}
    for i, key in enumerate(keys):
        for row in study.results[key]["profiles"]:
            value = row["counterexample"] is None if binary else row["classification"]
            check(value == answers[row["profile"]][i], key + " prediction differs from replay")
    projected = set().union(*(study.results[k]["tagOrder"] for k in keys))
    tags = set(study.tags) if catalog else projected
    if allow is not None:
        check(set(allow) <= tags, "unknown or out-of-scope question")
        tags = set(allow)
    result = design(selections, answers, tags)
    return dict(study=study.name, claims=keys, outcome="entailment" if binary else "classification",
                profileCount=len(selections), vectorCount=len(result["outcomeVectors"]),
                separatingSelections=list(separating_selections(study, keys, answers, binary)),
                questionGuide={t: study.tags[t] for t in result["questions"]},
                claimLabels={k: study.claims[k]["label"] for k in keys}, **result)


def summarize(studies):
    """Compare all-claim interviews, keeping each catalog's tag namespace local."""
    summary = {}
    dossiers = dict(count=0, adaptiveSavings=0, profiles=0, vectors=0, totalDepth=0,
                    depthEqualsDecisionCount=0, disjointReviews=0)
    for name, study in studies.items():
        result = interview(study, list(study.claims))
        if name in ("ch4", "ch5"):
            summary[name] = {k: result[k] for k in ("profileCount", "vectorCount", "fixedSize", "worstCaseDepth")}
            summary[name]["optimalChecklists"] = len(result["fixedSets"])
            summary[name]["separatedPairs"] = len(result["separatingSelections"])
            continue
        decisions = len(study.catalog["binding"]["dossier"]["readingVerdicts"])
        outcomes = result["profileOutcomes"]
        reviews = [set(p["selected"]) for k, p in study.profiles.items()
                   if k.startswith("Review") and outcomes[k] != outcomes["Raw"]]
        dossiers["count"] += 1
        dossiers["profiles"] += result["profileCount"]
        dossiers["vectors"] += result["vectorCount"]
        dossiers["totalDepth"] += result["worstCaseDepth"]
        dossiers["adaptiveSavings"] += result["fixedSize"] - result["worstCaseDepth"]
        dossiers["depthEqualsDecisionCount"] += result["worstCaseDepth"] == decisions
        dossiers["disjointReviews"] += (len(reviews) == decisions and all(reviews)
                                        and sum(map(len, reviews)) == len(set().union(*reviews)))
    return dict(summary, dossiers=dossiers)
