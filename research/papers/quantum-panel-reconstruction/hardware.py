"""Replay the published DDOT counts from IBM Melbourne and Rigetti Aspen-8.

Run with Python 3.10+ and --download to fetch two pinned data files.
The byte streams are scanned for literal count records only. No pickle
objects are constructed. The default cache is in this research checkout.
"""
from argparse import ArgumentParser
from pathlib import Path
from random import Random
from statistics import mean, median
from urllib.request import urlopen
import pickletools
from hashlib import sha256

def decode(data, n):
    """Read the literal DDOT count pairs. Never unpickle an object."""
    memo = []
    shots = {}
    state = "metadata"
    for op, arg, _ in pickletools.genops(data):
        if op.name == "MEMOIZE":
            memo.append(last)
            continue
        if op.name in ("BINGET", "LONG_BINGET"):
            arg = memo[arg]
        last = arg
        if arg == "results_dictionary_preprocessed":
            state = "input"
        elif op.name == "BUILD":
            state = "input"
        elif state == "next" and op.name == "SETITEMS" and n == 23:
            state = "input"
        elif state == "next" and op.name == "EMPTY_DICT" and n == 15:
            state = "skip"
        elif state in ("next", "input") and isinstance(arg, str) and len(arg) == n and set(arg) <= {"0", "1"}:
            if state == "input":
                assert arg not in shots
                counts = shots[arg] = {}
                state = "next"
            else:
                key = arg
                state = "count"
        elif state == "count" and op.name in ("BININT1", "BININT2"):
            assert key not in counts
            counts[key] = arg
            state = "next"
    return shots

ROOT = Path(__file__).resolve().parents[2] / "build" / "research" / "panel-data"
SOURCE = ("https://raw.githubusercontent.com/fbm2718/QREM/"
          "407a66797360ccbbad61ec817224dab87312645b/QREM/saved_data/mitigation_on_marginals/")
DATA = [
    ("mel", "ibmq_16_melbourne", 15, "2020_10_12", 724, 6135808,
     "b828eb90aadffe017e0ccacdc6ac5b862253cc3a4a493ba4f98b8ae8a2ea56b2"),
    ("asp", "ASPEN-8", 23, "2020_12_31", 504, 504000,
     "1147548bddc62520bf367e37be5790c6bff5adf462851b7e0950677fb118c92e")
]


def load(folder, record, download):
    tag, device, n, date, count, total, digest = record
    path = folder / (tag + ".pkl")
    if not path.exists() and download:
        url = SOURCE + f"{device}/number_of_qubits_{n}/{date}/DDOT/00_test_results_counts.pkl"
        with urlopen(url, timeout=90) as response:
            data = response.read(14_000_000)
    else:
        data = path.read_bytes()
    if sha256(data).hexdigest() != digest:
        raise ValueError(f"Unexpected data file for {device}")
    if not path.exists():
        path.parent.mkdir(parents=True, exist_ok=True)
        path.write_bytes(data)
    shots = decode(data, n)
    assert len(shots) == count
    assert sum(sum(row.values()) for row in shots.values()) == total
    # The IBM outcome strings use Qiskit's ordering. Inputs are already canonical.
    return {x: {(o[::-1] if tag == "mel" else o): v for o, v in row.items()}
            for x, row in shots.items()}


EVEN, ODD = (0, 3, 5, 6), (1, 2, 4, 7)


def panels(a):
    return {(mask, v): sum(x for i, x in enumerate(a) if i & mask == v)
            for mask in (3, 5, 6) for v in range(8) if v & mask == v}


def recover(pairs, count111):
    """Reconstruct the integer table from pair cells and a value for 111."""
    out = [None]*8
    out[7] = count111
    for w in reversed(range(7)):
        votes = [pairs[7 ^ bit, w] - out[w | bit]
                 for bit in (1, 2, 4) if not w & bit]
        assert len(set(votes)) == 1
        out[w] = votes[0]
    return out


def tv(a, b):
    return sum(abs(x/sum(a) - y/sum(b)) for x, y in zip(a, b))/2


def errors(x, counts, indices):
    a = [0]*8
    i, j, k = indices
    for o, number in counts.items():
        a[4*(o[i] != x[i])+2*(o[j] != x[j])+(o[k] != x[k])] += number
    return a

def split(a, rng):
    # Conditional Bernoulli split on the observed counts, independently per triple.
    train = [rng.getrandbits(c).bit_count() for c in a]
    test = [v-t for v, t in zip(a, train)]
    pairs = panels(train)
    base = recover(pairs, 0)
    low = max(-base[j] for j in ODD)
    high = min(base[j] for j in EVEN)
    assert low <= train[7] <= high and recover(pairs, train[7]) == train
    mid = recover(pairs, (low+high)/2)
    # At maximum entropy the product of even masses equals that of odd masses.
    # The first decreases and the second increases along the feasible segment.
    for _ in range(40 if high > low else 0):
        p = (low+high)/2
        if ((base[0]-p)*(base[3]-p)*(base[5]-p)*(base[6]-p) >
                (base[1]+p)*(base[2]+p)*(base[4]+p)*(base[7]+p)):
            low = p
        else:
            high = p
    p = (low+high)/2
    ent = [v+p if j in ODD else v-p for j, v in enumerate(base)]
    assert all(abs(q - pairs[k]) < 1e-8 for k, q in panels(ent).items())
    blend = [(v+w)/2 for v, w in zip(ent, train)]
    return [tv(c, test) for c in (mid, ent, train, blend)]


def replay(shots, n, repeats):
    widths, unknown, tables = [], [], []
    extreme = None
    for x, row in sorted(shots.items()):
        for i in range(0, n-2, 3):
            a = errors(x, row, (i, i+1, i+2))
            pair = panels(a)
            base = recover(pair, 0)
            low = max(-base[j] for j in ODD)
            high = min(base[j] for j in EVEN)
            assert low <= a[7] <= high and recover(pair, a[7]) == a
            left, right = recover(pair, low), recover(pair, high)
            assert min(left+right) >= 0 and panels(left) == panels(right) == pair
            width = 4*(high-low)/sum(a)
            assert abs(width-tv(left, right)) < 1e-12
            widths.append(width)
            unknown.append(high > low)
            if extreme is None or width > extreme[0]:
                extreme = (width, x, i, a, low, high)
            tables.append(a)
    print("tables, ambiguous, fraction", len(widths), sum(unknown), mean(unknown))
    print("TV diameter, median, mean, maximum", median(widths), mean(widths), max(widths))
    print("widest", extreme)
    series = []
    for seed in range(20261214, 20261214 + repeats):
        rng = Random(seed)
        scores = [split(a, rng) for a in tables]
        avgs = list(map(mean, zip(*scores)))
        series.append(avgs)
        if len(series) == 1:
            print("first split held-out TV, midpoint, entropy, extra count, blend", avgs)
            for i in (0, 1):
                swings = [r[2]-r[i] for r in scores]
                print("extra count closer, equal, farther vs", ("midpoint", "entropy")[i],
                      sum(v < -1e-12 for v in swings), sum(abs(v) <= 1e-12 for v in swings),
                      sum(v > 1e-12 for v in swings))
    print(repeats, "splits, mean held-out TV", list(map(mean, zip(*series))))
    for i in (0, 1, 3):
        diffs = [r[i]-r[2] for r in series]
        print(("midpoint", "entropy", "", "blend")[i], "minus extra count", min(diffs), max(diffs))


def matched(shots, n):
    # Keep all other inputs fixed as one prepared bit changes.
    observed, bound, active, unexpected = [], [], [], []
    probes = {t: [] for t in (0.1, 0.25, 0.5, 0.75, 0.9)}
    for x in sorted(shots):
        for i in range(n):
            if x[i] != '0':
                continue
            y = x[:i] + '1' + x[i+1:]
            if y not in shots:
                continue
            js = (i, (i+1) % n, (i+2) % n)
            # Flip output labels relative to the common zero-input string x.
            # The ideal device emits 000 for x and 100 for y.
            a, b = [errors(x, shots[z], js) for z in (x, y)]
            p = (a[7]/sum(a) + b[7]/sum(b))/2
            delta = max(1-panels(v)[m, w & m]/sum(v)
                        for v, w in ((a, 0), (b, 4)) for m in (3, 5, 6))
            d = max(1-a[0]/sum(a), 1-b[4]/sum(b))
            q = min(1, 8*p+6*delta)
            assert d <= q+1e-12 and d <= 1.5*delta+1e-12
            for t, samples in probes.items():
                rate = t*a[7]/sum(a) + (1-t)*b[7]/sum(b)
                limit = min(1, 4*rate/min(t, 1-t) + 6*delta)
                assert q <= limit + 1e-12
                samples.append(limit)
            observed.append(d)
            bound.append(q)
            active.append(q < 1)
            unexpected.append(p)
    if observed:
        for t, samples in probes.items():
            print("input weight, uncapped cases, mean capped bound", t,
                  sum(z < 1 for z in samples), mean(samples))
        print("matched, bound below one", len(observed), sum(active))
        print("median error, limit, rate", median(observed), median(bound), median(unexpected))


if __name__ == "__main__":
    args = ArgumentParser()
    args.add_argument("--cache", type=Path, default=ROOT)
    args.add_argument("--download", action="store_true")
    args.add_argument("--splits", type=int, default=20)
    options = args.parse_args()
    if options.splits < 1:
        args.error("--splits must be positive")
    for dataset in DATA:
        results = load(options.cache, dataset, options.download)
        print(dataset[1], len(results), "inputs,", dataset[5], "shots")
        replay(results, dataset[2], options.splits)
        matched(results, dataset[2])
