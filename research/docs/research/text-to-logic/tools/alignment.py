"""Build synchronized switch tests over the portable Stage 1 dossiers.

An axis means applying a recorded decision in a documentary experiment.
Aligning repeated reading IDs is optional and never identifies sources.
"""
from collections import Counter, defaultdict
from itertools import combinations
from math import comb, prod

from completion import Coverage, legal
from interview import predict
from overlay_replay import check


def columns(size):
    """Raw is row zero. Rotate strict majorities to spread the work."""
    m = size-1
    emitted = set()
    for subset in combinations(range(m), m//2+1):
        for shift in range(m):
            rows = frozenset((i+shift) % m + 1 for i in subset)
            if rows not in emitted:
                emitted.add(rows)
                yield rows


class Alignment:
    def __init__(self, studies, data, separate=False):
        self.axes = defaultdict(list)
        self.local = {}
        self.models = {}
        self.groups = {}
        self.separate = separate
        self.stats = Counter()
        self.status = {}
        for item in data["philology"]:
            group = item["dossierId"]
            study = studies[group]
            model = self.models[group] = Coverage(study, binary=True)
            keys = [f"apply{i+1}" for i in range(len(item["readingVerdicts"]))]
            # Prove the product for these inputs. No implication about a
            # revised model with dependencies between decisions is assumed.
            check(set(keys) == set(model.keys) and len(keys) == len(model.groups)
                  and len(set(model.owner.values())) == len(keys), group + " product structure")
            self.groups[group] = []
            self.stats["legalSelections"] += prod(map(len, model.options))
            self.stats["binaryVectors"] += 2**len(keys)
            self.stats["recordedBinaryVectors"] += len({
                tuple(model.value(k, row) for k in keys) for row in model.register})
            for a, b in combinations(keys, 2):
                seen = {(model.value(a, x), model.value(b, x)) for x in model.register}
                check({(False, False), (False, True), (True, False)} <= seen, group + " recorded pairs")
                self.stats["withinPairs"] += 1
                self.stats["missingJoint"] += int((True, True) not in seen)
            for i, (key, decision) in enumerate(zip(keys, item["readingVerdicts"], strict=True), 1):
                ref = decision["readingId"]
                occurrence = group + "/" + key
                axis = ref if ref and not separate else occurrence
                options = model.options[model.owner[key]]
                check(len(options) in (2, 3) and not options[0] and
                      model.scope[key] == model.groups[model.owner[key]] and
                      all(model.value(key, v) == (v == options[-1]) for v in options),
                      occurrence + " switch states")
                check(any(x["site"] == "decision" + str(i) for x in study.claims[key]["evidence"]),
                      occurrence + " binding")
                check(axis not in self.groups[group], occurrence + " repeated decision inside dossier")
                current = (decision["status"], len(options))
                check(self.status.setdefault(axis, current) == current, occurrence + " discordant status")
                self.axes[axis].append(occurrence)
                self.groups[group].append(axis)
                self.local[group, axis] = (key, options)
                self.stats["occurrences"] += 1
                self.stats["withoutReadingId"] += int(not ref)
        users = defaultdict(set)
        by_area = Counter()
        for c in data["conclusions"]:
            ids = {r for entry in c["sourceBindings"] for r in entry["readingIds"] if r in self.axes}
            if ids:
                by_area[c["domainCode"]] += 1
            for key in sorted(ids):
                users[key].add(c["id"])
        self.users = {key: sorted(values) for key, values in sorted(users.items())}
        self.by_area = dict(sorted(by_area.items()))

    def assign(self, within):
        """Give shared IDs the same column. Reuse private columns only between dossiers."""
        needed = max(map(len, self.groups.values())) if within else len(self.axes)
        size = 3
        while comb(size-1, (size-1)//2+1) < needed:
            size += 1
        previous = comb(size-2, (size-2)//2)
        check(previous < needed, "Sperner lower bound is inconclusive for this width")
        pool = iter(columns(size))
        if not within:
            assignment = {k: next(pool) for k in sorted(self.axes)}
        else:
            shared = sorted(k for k, uses in self.axes.items() if len(uses) > 1)
            check(len(shared) <= needed, "shared decisions require a separate coloring argument")
            assignment = {k: next(pool) for k in shared}
            for group in self.groups.values():
                used = {assignment[k] for k in group if k in assignment}
                free = (s for s in columns(size) if s not in used)
                for k in group:
                    if k not in assignment:
                        assignment[k] = next(free)
        return size, previous, assignment

    def project(self, assigned, i):
        """Return legal local switch lists for one global comparison round."""
        row = {}
        for group, keys in self.groups.items():
            selection = set()
            for axis in keys:
                _, options = self.local[group, axis]
                positives = assigned[axis]
                if i in positives:
                    selection.update(options[-1])
                elif len(options) == 3 and i > 0 and all(j in positives for j in range(1, i)):
                    # Exercise the intermediate qualifier once, keeping Raw empty.
                    selection.update(options[1])
            row[group] = sorted(selection)
        return row

    def verify(self, size, assignment, rows, within):
        """Recompute every output before checking all pairs by bit operations."""
        check(set(assignment) == self.axes.keys() and len(rows) == size, "plan shape")
        observed = defaultdict(int)
        for group, keys in self.groups.items():
            model = self.models[group]
            selections = [frozenset(row[group]) for row in rows]
            check(not selections[0] and all(legal(model.study, s) for s in selections),
                  group + " invalid profile")
            for axis in keys:
                key, options = self.local[group, axis]
                check({s & model.scope[key] for s in selections} == set(options), group + " local coverage")
                actual = {i for i, s in enumerate(selections) if predict(model.study, key, s, True)}
                check(actual == assignment[axis], group + " inconsistent column " + axis)
                observed[axis] = sum(1 << i for i in actual)
        groups = self.groups.values() if within else [list(self.axes)]
        pairs = 0
        for group in groups:
            for a, b in combinations(group, 2):
                x, y = observed[a], observed[b]
                check(x & y and x & ~y and y & ~x and (x | y) < (1 << size)-1, a + " / " + b)
                pairs += 1
        return pairs

    def report(self, within=False, row=None, details=False):
        size, previous, assignment = self.assign(within)
        check(row is None or 0 <= row < size, f"round must be between 0 and {size-1}")
        rows = [self.project(assignment, i) for i in range(size)]
        compared = self.verify(size, assignment, rows, within)
        largest = max(self.groups, key=lambda g: len(self.groups[g]))
        result = dict(scope="within" if within else "global", repeatedIdsAligned=not self.separate,
                      dossiers=len(self.models), decisions=len(self.axes), projections=dict(self.stats),
                      largestDossier=largest, largestWidth=len(self.groups[largest]),
                      pairsChecked=compared, minimumRounds=size, previousCapacityBound=previous,
                      positiveCounts=[sum(i in col for col in assignment.values()) for i in range(size)])
        if not self.separate:
            result.update(shared={k: v for k, v in self.axes.items() if len(v) > 1},
                          boundReadingIds=len(self.users), conclusionsByArea=self.by_area)
        if details:
            result.update(columns={k: sorted(v) for k, v in assignment.items()},
                          occurrences=dict(self.axes), rounds=rows)
            if not self.separate:
                result["readingUsers"] = self.users
        if row is not None:
            result.update(roundIndex=row, selections=rows[row])
        return result
