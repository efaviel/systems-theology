"""Finite shared-offset experiments. Run python -B -m tools.research.contrasts."""

from collections.abc import Callable, Hashable, Iterable, Sequence
from dataclasses import dataclass
from fractions import Fraction
from itertools import combinations


Number = int | Fraction | str
Interval = tuple[Fraction, Fraction]


def exact(value: Number) -> Fraction:
    if not isinstance(value, (int, Fraction, str)) or isinstance(value, bool):
        raise TypeError("Use integers, Fractions or rational strings, not floats")
    return Fraction(value)


@dataclass(frozen=True)
class Candidate:
    signal: tuple[Fraction, ...]
    error: tuple[Fraction, ...]

    def __init__(self, signal: Iterable[Number], error: Iterable[Number]):
        object.__setattr__(self, "signal", tuple(map(exact, signal)))
        object.__setattr__(self, "error", tuple(map(exact, error)))
        if len(self.signal) != len(self.error) or any(e < 0 for e in self.error):
            raise ValueError("Each signal needs one nonnegative error bound")


@dataclass(frozen=True)
class Witness:
    record: tuple[Fraction, ...]
    x_faults: frozenset[Hashable]
    y_faults: frozenset[Hashable]
    # The x offset is zero, by translation of the entire record.
    y_offset: Fraction


@dataclass(frozen=True)
class Contrast:
    intervals: dict[Hashable, Interval | None]
    depth: int
    offset: Fraction
    excluded: tuple[Hashable, ...]
    witness: Witness | None

    @property
    def minimum_failures(self) -> int:
        """Smallest size of the union of the two possible failure sets."""
        return len(self.intervals) - self.depth


def contrast(x: Candidate, y: Candidate, origins: Sequence[Hashable], f: int) -> Contrast:
    """Compute the minimum union of faults and, if possible, one common record."""
    if type(f) is not int or f < 0:
        raise ValueError("Each account needs a nonnegative integer fault budget")
    if len(x.signal) != len(y.signal) or len(origins) != len(x.signal):
        raise ValueError("Both candidates and the origin list must cover the same rows")

    intervals: dict[Hashable, Interval | None] = {}
    for i, group in enumerate(origins):
        gap = x.signal[i] - y.signal[i]
        radius = x.error[i] + y.error[i]
        lo, hi = gap - radius, gap + radius
        if group in intervals:
            previous = intervals[group]
            if previous is None:
                continue  # An internally inconsistent origin can never be kept.
            lo, hi = max(lo, previous[0]), min(hi, previous[1])
        intervals[group] = (lo, hi) if lo <= hi else None

    # At coincident endpoints add all starts before removing any ends.
    events = []
    for bounds in intervals.values():
        if bounds is not None:
            events.extend(((bounds[0], 0), (bounds[1], 1)))
    active = depth = 0
    offset = Fraction(0)
    for point, end in sorted(events):
        active += -1 if end else 1
        if active > depth:
            depth, offset = active, point

    excluded = tuple(group for group, bounds in intervals.items()
                     if bounds is None or not bounds[0] <= offset <= bounds[1])
    witness = None
    if len(excluded) <= 2 * f:
        a, b = frozenset(excluded[:f]), frozenset(excluded[f:])
        record = []
        for i, group in enumerate(origins):
            left, right = x.signal[i], y.signal[i] + offset
            if group in a:
                record.append(right)
            elif group in b:
                record.append(left)
            else:
                record.append(max(left - x.error[i], right - y.error[i]))
        witness = Witness(tuple(record), a, b, offset)
    return Contrast(intervals, depth, offset, excluded, witness)


@dataclass(frozen=True)
class Proxy:
    cuts: tuple[Fraction, ...]
    ranks: tuple[int, ...]


def observable_proxy(scores: Sequence[Number], values: Iterable[Sequence[Number]],
                     overlap: Callable[[int, int], bool]) -> Proxy:
    """Keep nontrivial score cuts passing all cross-pair tests in ObservableProxy."""
    p = tuple(map(exact, scores))
    worlds = [tuple(map(exact, row)) for row in values]
    if any(len(row) != len(p) for row in worlds):
        raise ValueError("Each value scenario must cover all choices")
    levels = sorted(set(p))
    index = {score: i for i, score in enumerate(levels)}
    # A conflicting pair blocks every boundary from its lower level up to,
    # but excluding, its higher level. Mark that range in a difference array.
    delta = [0] * len(levels)
    for i, j in combinations(sorted(range(len(p)), key=p.__getitem__), 2):
        if p[i] == p[j]:
            continue
        if overlap(i, j) or any(v[i] > v[j] for v in worlds):
            delta[index[p[i]]] += 1
            delta[index[p[j]]] -= 1
    cuts, ranks = [], {}
    blocked = 0
    for level, change in zip(levels, delta):
        ranks[level] = len(cuts)
        blocked += change
        if not blocked and level < levels[-1]:
            cuts.append(level)
    return Proxy(tuple(cuts), tuple(ranks[score] for score in p))


def singleton_panel(counts: tuple[int, int, int], epsilon: Number) -> list[Candidate]:
    """Columns are internal, clamp, proxy for the three singleton menu types."""
    if len(counts) != 3 or any(type(n) is not int or n < 0 for n in counts):
        raise ValueError("Supply three nonnegative menu counts")
    if exact(epsilon) < 0:
        raise ValueError("Negative tolerance")
    menus = [i for i, count in enumerate(counts) for _ in range(count)]
    return [Candidate((int(i == j) for j in menus), [epsilon] * len(menus))
            for i in range(3)]


def demo() -> None:
    print("Each candidate can lose one trial. Pair order: internal/clamp, internal/proxy, clamp/proxy")
    for counts, epsilon in [((2, 2, 1), "1/5"), ((2, 2, 1), "1/4"),
                            ((3, 3, 3), "1/4"), ((3, 3, 3), "49/100"),
                            ((3, 3, 3), "1/2")]:
        candidates = singleton_panel(counts, epsilon)
        costs = [contrast(x, y, range(sum(counts)), 1).minimum_failures
                 for x, y in combinations(candidates, 2)]
        print(f"{counts}  epsilon={epsilon:>6}  minimum unions={costs}  recover={min(costs) > 2}")

    x, y, _ = singleton_panel((2, 2, 1), "1/5")
    print("Repeats grouped by menu:", contrast(x, y, "AABBC", 1).witness)

    candidates = [Candidate(row, [0, 0]) for row in [(0, 0), (0, 1), (2, 2), (0, 2), (0, 3)]]

    def overlap(i, j):
        return contrast(candidates[i], candidates[j], "AB", 0).witness is not None

    proxy = observable_proxy(range(5), [range(5), (0, 1, 2, 4, 3)], overlap)
    print("Observable cuts:", tuple(map(str, proxy.cuts)), "ranks:", proxy.ranks)


if __name__ == "__main__":
    demo()
