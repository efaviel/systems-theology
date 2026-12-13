"""Exact finite coverage certificates for portable TextLogic profiles.

A candidate is optimal only when a checked suite meets a matching packing
of mutually incompatible missing observations. Search alone proves nothing.
"""
from collections import Counter
from dataclasses import dataclass
from itertools import combinations, product
from math import prod
from random import Random

from interview import predict, sort_key
from overlay_replay import check, powerset


def components(study):
    """Connect constraints and coordinates of one output so factors compose freely."""
    groups = []
    edges = [set(t["requires"]) | {k} for k, t in study.tags.items()]
    edges += list(study.exclusions)
    edges += [set(r["tagOrder"]) for r in study.results.values() if r["tagOrder"]]
    for edge in edges:
        touching = [g for g in groups if g & edge]
        groups = [g for g in groups if not g & edge] + [frozenset(edge).union(*touching)]
    return sorted(groups, key=sort_key)


def legal(study, selection):
    return (selection <= study.tags.keys() and not any(e <= selection for e in study.exclusions)
            and all(set(study.tags[t]["requires"]) <= selection and
                    study.tags[t]["interventionKind"] not in ("grammarDefect", "missingGrammarRule")
                    for t in selection))


def numeric_table(result):
    """Evaluate the exported bit problem independently of support-based prediction."""
    problem = result["problem"]
    valid = {s: any(set(r) <= s for r in problem["routes"])
             for s in powerset(range(problem["size"])) if not any(set(e) <= s for e in problem["exclusions"])}
    entails = {s for s in valid if all(v for w, v in valid.items() if s <= w)}
    table = {}
    for s in valid:
        if frozenset() in entails:
            verdict = "rawEntailed"
        elif s in entails:
            verdict = "minimalSupport" if all(s - {i} not in entails for i in s) else "conditionallyEntailed"
        elif any(v for w, v in valid.items() if s <= w):
            verdict = "underdetermined"
        else:
            verdict = "refuted"
        table[frozenset(result["tagOrder"][i] for i in s)] = verdict
    return table


@dataclass
class Requirement:
    description: dict
    allowed: dict  # factor index -> permitted local settings

    def conflicts(self, other):
        return any(self.allowed[i].isdisjoint(other.allowed[i]) for i in self.allowed.keys() & other.allowed.keys())


def packing(tasks):
    """Find a lower bound using pairwise incompatible obligations."""
    adjacency = [set() for _ in tasks]
    for i, j in combinations(range(len(tasks)), 2):
        if tasks[i].conflicts(tasks[j]):
            adjacency[i].add(j)
            adjacency[j].add(i)
    best = []
    for start in range(len(tasks)):
        clique, pool = [start], adjacency[start]
        while pool:
            node = max(pool, key=lambda i: (len(pool & adjacency[i]), -i))
            clique.append(node)
            pool = pool & adjacency[node]
        if len(clique) > len(best):
            best = clique
    return sorted(best)


def propose(options, tasks, size):
    """Seeded coordinate search for a witness at the certified lower bound."""
    if not tasks:
        return []
    # A row covers a task iff every factor allows the row's local setting.
    allowed = [[sum(1 << j for j, task in enumerate(tasks)
                    if i not in task.allowed or s in task.allowed[i]) for s in choices]
               for i, choices in enumerate(options)]
    full = (1 << len(tasks)) - 1

    def mask(row, skip=None):
        bits = full
        for i, v in enumerate(row):
            if i != skip:
                bits &= allowed[i][v]
        return bits

    rng = Random(101)
    coordinates = list(product(range(size), range(len(options))))
    for _ in range(24):
        rows = [[rng.randrange(len(choices)) for choices in options] for _ in range(size)]
        hits = [mask(row) for row in rows]
        for _ in range(60):
            rng.shuffle(coordinates)
            for j, i in coordinates:
                needed = full
                for k, bits in enumerate(hits):
                    if k != j:
                        needed &= ~bits
                other = mask(rows[j], i)
                scores = [(bits & other & needed).bit_count() for bits in allowed[i]]
                best = max(scores)
                value = rng.choice([v for v, score in enumerate(scores) if score == best])
                rows[j][i] = value
                hits[j] = other & allowed[i][value]
            missing = full
            for bits in hits:
                missing &= ~bits
            if not missing:
                return [frozenset().union(*(options[i][v] for i, v in enumerate(row))) for row in rows]
    raise ValueError(f"no matching certificate found at lower bound {size}, optimal size unresolved")


class Coverage:
    def __init__(self, study, binary):
        self.study = study
        self.binary = binary
        self.register = [frozenset(p["selected"]) for p in study.profiles.values()]
        self.groups = components(study)
        self.options = [sorted((x for x in powerset(sorted(g)) if legal(study, x)), key=sort_key)
                        for g in self.groups]
        self.keys = [k for k, r in study.results.items() if r["tagOrder"]]
        self.owner, self.scope, self.table = {}, {}, {}
        for k, result in study.results.items():
            study.replay(k)
            if k not in self.keys:
                continue
            self.scope[k] = frozenset(result["tagOrder"])
            owner, = [i for i, g in enumerate(self.groups) if self.scope[k] <= g]
            self.owner[k] = owner
            table = numeric_table(result)
            self.table[k] = {}
            for row in self.options[owner]:
                local = row & self.scope[k]
                verdict = table[local]
                value = verdict not in ("refuted", "underdetermined") if binary else verdict
                check(value == predict(study, k, row, binary), k + " profile semantics")
                self.table[k][local] = value
        self.tasks = self.requirements()

    def value(self, key, row):
        return self.table[key][row & self.scope[key]]

    def pairs(self, a, b):
        if self.owner[a] == self.owner[b]:
            return {(self.value(a, x), self.value(b, x)) for x in self.options[self.owner[a]]}
        return set(product(self.table[a].values(), self.table[b].values()))

    def requirements(self):
        tasks = []
        for k in self.keys:
            i, scope = self.owner[k], self.scope[k]
            missing = self.table[k].keys() - {s & scope for s in self.register}
            for setting in sorted(missing, key=sort_key):
                allowed = {i: {x for x in self.options[i] if x & scope == setting}}
                tasks.append(Requirement(dict(claim=k, projection=sorted(setting)), allowed))
        for a, b in combinations(self.keys, 2):
            seen = {(self.value(a, x), self.value(b, x)) for x in self.register}
            for left, right in sorted(self.pairs(a, b) - seen):
                values = {a: left, b: right}
                allowed = {i: {x for x in self.options[i] if all(
                    self.value(k, x) == v for k, v in values.items() if self.owner[k] == i)}
                           for i in (self.owner[a], self.owner[b])}
                tasks.append(Requirement(dict(pair=values), allowed))
        return tasks

    def realizes(self, item, row):
        if "pair" in item:
            return all(predict(self.study, k, row, self.binary) == v for k, v in item["pair"].items())
        return row & self.scope[item["claim"]] == set(item["projection"])

    def verify(self, rows, bound):
        """Recheck lower and upper certificates without the optimizer's row masks."""
        check(len(rows) == len(bound) and len(set(rows)) == len(rows), "completion size")
        check(all(legal(self.study, x) and x not in self.register for x in rows), "illegal or old profile")
        for j in bound:
            task = self.tasks[j]
            for i, allowed in task.allowed.items():
                item = task.description
                if "pair" in item:
                    item = dict(pair={k: v for k, v in item["pair"].items() if self.owner[k] == i})
                check(allowed == {x for x in self.options[i] if self.realizes(item, x)},
                      "incorrect lower bound domain")
        check(all(self.tasks[j].conflicts(self.tasks[k]) for j, k in combinations(bound, 2)),
              "lower bound obligations overlap")
        combined = self.register + rows
        for k in self.keys:
            check({s & self.scope[k] for s in combined} == self.table[k].keys(), k + " missing projection")
        columns = {k: [predict(self.study, k, x, self.binary) for x in combined] for k in self.keys}
        for a, b in combinations(self.keys, 2):
            check(set(zip(columns[a], columns[b])) == self.pairs(a, b), f"missing pair {a}, {b}")
        check(all(not any(self.realizes(self.tasks[j].description, x) for x in self.register)
                  for j in bound), "existing profile covers lower bound")

    def report(self, details=False):
        bound = packing(self.tasks)
        rows = propose(self.options, self.tasks, len(bound))
        self.verify(rows, bound)
        factor_counts = [len({tuple(self.value(k, x) for k in self.keys if self.owner[k] == i)
                              for x in choices}) for i, choices in enumerate(self.options)]
        vectors = {tuple(self.value(k, x) for k in self.keys) for x in self.register}
        projection_gaps = sum("projection" in t.description for t in self.tasks)
        missing = {k: sorted(set(self.table[k].values()) - {self.value(k, s) for s in self.register})
                   for k in self.keys}
        stats = dict(profiles=len(self.register), legalSelections=prod(map(len, self.options)),
                     observedVectors=len(vectors), possibleVectors=prod(factor_counts),
                     variableClaims=len(self.keys), missingProjections=projection_gaps,
                     missingPairs=len(self.tasks) - projection_gaps, minimumAdditional=len(rows))
        aliases, equivalent = [], []
        for a, b in combinations(self.keys, 2):
            if any(self.value(a, x) != self.value(b, x) for x in self.register):
                continue
            witness = next((i for i, x in enumerate(rows) if self.value(a, x) != self.value(b, x)), None)
            if witness is not None:
                aliases.append(dict(claims=[a, b], witnessIndex=witness))
            else:
                equivalent.append([a, b])
        if self.binary:
            gaps = [t.description["pair"] for t in self.tasks if "pair" in t.description]
            stats["missingCoentailments"] = sum(all(pair.values()) for pair in gaps)
            stats["spuriousImplications"] = sum(sum(pair.values()) == 1 for pair in gaps)
            stats["vacuousAmongSpurious"] = sum(
                not any(self.value(k, x) for x in self.register)
                for pair in gaps if sum(pair.values()) == 1 for k, v in pair.items() if v)
        result = dict(study=self.study.name, target="entailment" if self.binary else "classification",
                      stats=stats, missingVerdicts={k: v for k, v in missing.items() if v},
                      separatedAliases=aliases, equivalentPairs=equivalent,
                      lowerBound=[self.tasks[j].description for j in bound],
                      additionalSelections=[sorted(x) for x in rows])
        if self.binary:
            result["survivingImplications"] = [
                dict(antecedent=a, consequent=b) for a in self.keys for b in self.keys
                if a != b and (True, False) not in self.pairs(a, b)]
        if details:
            result["gaps"] = [dict(t.description, witnessIndex=next(
                i for i, x in enumerate(rows) if self.realizes(t.description, x))) for t in self.tasks]
        return result


def dossier_summary(studies, binary=False):
    totals, sizes, plans = Counter(), Counter(), {}
    for name, study in studies.items():
        if name.startswith("PHIL."):
            result = Coverage(study, binary).report()
            totals.update(result["stats"])
            sizes[result["stats"]["minimumAdditional"]] += 1
            plans[name] = result["additionalSelections"]
    return dict(dossiers=len(plans), totals=dict(totals), minimumSizeCounts=dict(sizes),
                additionalSelections=plans)
