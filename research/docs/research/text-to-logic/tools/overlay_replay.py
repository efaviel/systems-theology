"""Independent finite replay of the published schema 1 overlay experiments."""
import hashlib
import json
from itertools import combinations, product


def check(ok, context):
    if not ok:
        raise ValueError(context)


def index(rows, key="id"):
    result = {r[key]: r for r in rows}
    check(len(result) == len(rows), f"duplicate {key}")
    return result


def digest(text):
    return hashlib.sha256(text.encode("utf-8")).hexdigest()


def wire(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",", ":"))


def powerset(order):
    for mask in product((False, True), repeat=len(order)):
        yield frozenset(k for k, on in zip(order, mask) if on)


def minimal(sets):
    return [s for s in sets if not any(t < s for t in sets)]


def cuts(order, supports):
    # An empty route cannot be broken by withdrawing assumptions.
    if not supports or frozenset() in supports:
        return []
    return minimal([s for s in powerset(order) if all(s & r for r in supports)])


def check_family(rows, expected, context):
    check(len(rows) == len(expected) and all(len(row) == len(set(row)) for row in rows)
          and set(map(frozenset, rows)) == set(expected), context)


class Study:
    def __init__(self, bundle, report, grammar):
        self.catalog = catalog = bundle["catalog"]
        self.name = name = catalog["catalogId"]
        check(bundle["schema"] == 1 and catalog["grammarHash"] == grammar, name + " grammar")
        catalog_hash = digest(wire(catalog))
        self.profiles = index(bundle["profiles"])
        check(not self.profiles["Raw"]["selected"], name + " Raw")
        check(digest(catalog_hash + wire(bundle["profiles"])) == report["runHash"], name + " digest")
        self.sites = index(catalog["witnesses"])
        for site, w in self.sites.items():
            check(digest(w["text"]) == w["anchor"]["sourceHash"]
                  and bool(w["text"].strip()) == (w["status"] != "lacuna"), name + " " + site)
        self.tags = index(catalog["tags"])
        self.claims = index(catalog["claims"])
        self.results = index(report["claims"])
        check(self.claims.keys() == self.results.keys(), name + " claims")
        self.exclusions = [frozenset((x, y)) for x, y in combinations(self.tags, 2)
                           if self.incompatible(x, y)]
        for key, tag in self.tags.items():
            check(set(tag["conflictsWith"]) <= self.tags.keys() and
                  key not in self.expand(tag["requires"]), name + " dependencies " + key)
        for key, row in self.profiles.items():
            chosen = row["selected"]
            check(row["grammarHash"] == grammar and row["catalogHash"] == catalog_hash
                  and len(set(chosen)) == len(chosen) and set(chosen) == self.expand(chosen),
                  name + " invalid or conflicting profile " + key)

    def incompatible(self, x, y):
        left, right = self.tags[x], self.tags[y]
        if x in right["conflictsWith"] or y in left["conflictsWith"]:
            return True
        (kind, a), = left["action"].items()
        (other, b), = right["action"].items()
        if kind != other or kind == "connect":
            return False
        u, v = (self.sites[action["site"]]["anchor"] for action in (a, b))
        if any(u[k] != v[k] for k in ("editionId", "passageId", "startToken")):
            return False
        if kind == "selectReading":
            return a["choiceKey"] == b["choiceKey"] and a["option"] != b["option"]
        if kind == "selectSense":
            return a["lemmaName"] == b["lemmaName"] and a["senseId"] != b["senseId"]
        field = {"interpretFigure": "mode", "selectWitness": "witnessId",
                 "admitReconstruction": "completionId", "resolveReferent": "referent"}[kind]
        return a[field] != b[field]

    def expand(self, ids):
        pending, seen = list(ids), set()
        while pending:
            key = pending.pop()
            if key not in seen:
                seen.add(key)
                pending.extend(self.tags[key]["requires"])
        check(not any(pair <= seen for pair in self.exclusions), self.name + " incompatible actions")
        return frozenset(seen)

    def replay(self, key):
        claim, result = self.claims[key], self.results[key]
        where = f"{self.name}/{key} "
        check(claim["evidence"] and claim["routes"], where + "empty experiment")
        for obs in claim["evidence"]:
            w = self.sites[obs["site"]]
            check(obs["status"] == w["status"] and bool(obs["contains"]) == (w["status"] != "lacuna")
                  and all(s and s in w["text"] for s in obs["contains"]), where + "observation")
        routes = minimal(set(self.expand(r) for r in claim["routes"]))
        core = frozenset.union(*routes)
        related = core.union(*(pair for pair in self.exclusions if pair & core))
        order = [k for k in self.tags if k in related]
        problem = result["problem"]
        check(order == result["tagOrder"] and len(order) == problem["size"] <= 7,
              where + "switch projection or unsupported bound")
        pairs = [pair for pair in self.exclusions if pair <= related]
        check_family(problem["exclusions"], [frozenset(map(order.index, p)) for p in pairs],
                     where + "exclusions")
        check_family(problem["routes"], [frozenset(map(order.index, r)) for r in routes],
                     where + "routes")

        # World bits vary independently. Only declared profiles and routes require closure.
        worlds = {s: any(r <= s for r in routes) for s in powerset(order)
                  if not any(pair <= s for pair in pairs)}
        positive = [s for s, holds in worlds.items() if holds]
        negative = [s for s, holds in worlds.items() if not holds]
        entailed = {s for s in worlds if not any(s <= n for n in negative)}
        supports = minimal(entailed)
        check_family(result["minimalSupports"], supports, where + "supports")
        check_family(result["minimalHittingSets"], cuts(order, supports), where + "cuts")
        necessary = frozenset.intersection(*supports)
        check(result["globallyNecessary"] == [t for t in order if t in necessary], where + "necessary")
        expected = {(s, t) for s in supports for t in s}
        for dep in result["dependencies"]:
            support, tag = frozenset(dep["support"]), dep["remove"]
            world = frozenset(dep["counterexample"])
            check((support, tag) in expected and support - {tag} <= world and world in negative,
                  where + "deletion witness")
            expected.remove((support, tag))
        check(not expected, where + "missing deletions")

        rows = index(result["profiles"], "profile")
        check(rows.keys() == self.profiles.keys(), where + "profile coverage")
        selections = []
        for profile, row in rows.items():
            context = where + profile
            selected = related.intersection(self.profiles[profile]["selected"])
            selections.append([i for i, k in enumerate(order) if k in selected])
            active = [s for s in supports if s <= selected]
            for label, candidates in (("counterexample", negative), ("confirmingWorld", positive)):
                given = row[label]
                if given is None:
                    check(not any(selected <= w for w in candidates), context + " missing " + label)
                else:
                    check(len(given) == len(set(given)) and selected <= set(given)
                          and frozenset(given) in candidates, context + " invalid " + label)
            if frozenset() in entailed:
                verdict = "rawEntailed"
            elif selected in supports:
                verdict = "minimalSupport"
            elif selected in entailed:
                verdict = "conditionallyEntailed"
            elif any(selected <= w for w in positive):
                verdict = "underdetermined"
            else:
                verdict = "refuted"
            check(verdict == row["classification"], context + " verdict")
            check_family(row["hittingSets"], cuts(selected, active), context + " cuts")
            if "supports" in row:
                check_family(row["supports"], active, context + " supports")
        if "selections" in result:
            check(result["selections"] == selections and result["label"] == claim["label"],
                  where + "selection or label")
        # Raw is an admissible registered profile, so invariance implies Raw entailment.
        check(result["profileInvariant"] == (frozenset() in entailed), where + "invariance")

        # Try every observation mask, including masks with incompatible switches.
        # A mask only names coordinates. It does not turn those switches on.
        union = frozenset.union(*supports)
        for mask in powerset(order):
            preserves = all((s in entailed) == (s & mask in entailed) for s in worlds)
            check(preserves == (union <= mask), where + "projection equivalence")
        return {"study": self.name, "claim": key, "worlds": len(worlds), "masks": 2 ** len(order),
                "union": sorted(union), "intersection": sorted(necessary),
                "intersectionLosses": sum(s & necessary not in entailed for s in entailed)}
