"""Audit a completed checkpoint using Python's standard library.

The degree sequences used here are generated without any poset enumeration.
Every nondecreasing d_i <= i is realized by taking the first d_i old points
as the past at row i.
"""

from argparse import ArgumentParser
from collections import Counter, defaultdict
from hashlib import sha256
from pathlib import Path
from struct import Struct
import gzip
import json


TOTAL = (1, 1, 2, 5, 16, 63, 318, 2045, 16999, 183231, 2567284,
         46749427, 1104891746, 33823827452)
CONNECTED = (0, 1, 1, 3, 10, 44, 238, 1650, 14512, 163341, 2360719,
             43944974, 1055019099, 32664984238)
COUNT_FIELDS = ("Raw", "Kept", "Types", "Connected", "Restored",
                "Candidates", "Strong", "EqualDeck", "Dual", "Hits")
SHARD_RECORD = Struct(">11Q")


def degrees(start, stop, low, code):
    if start == stop:
        yield code
        return
    for degree in range(low, start + 1):
        yield from degrees(start + 1, stop, degree, code | (degree << (4 * start)))


def checkpoint_bytes(path):
    data = path.read_bytes()
    return gzip.decompress(data) if path.suffix == ".gz" else data


def records(path, partial=False):
    source = checkpoint_bytes(path)
    if source and not source.endswith(b"\n"):
        if not partial:
            raise ValueError("Incomplete final checkpoint line")
        source = source[:source.rfind(b"\n") + 1]
    for line in source.splitlines():
        if line:
            yield json.loads(line)


def check_chain_prefix(rows, n, k, depth):
    # A full sorted degree prefix 0,1,...,c forces an ordinal sum
    # C_c + Q: its first c points lie below every remaining point.
    q = 7
    c = n - q
    if c < 1 or depth <= c or k < q:
        return
    natural = set()
    lower = [0] * q
    sent = [0] * q
    expected = defaultdict(Counter)
    catalogue = 0

    def fill_orbit(t, used, word):
        if t == q:
            natural.add(word)
            return
        for x, past in enumerate(lower):
            if used & (1 << x) or past & ~used:
                continue
            row = sum(sent[y] for y in range(q) if past & (1 << y))
            sent[x] = 1 << t
            fill_orbit(t + 1, used | (1 << x), word | (row << (t * (t-1) // 2)))

    def visit(i, word):
        nonlocal catalogue
        if i < q:
            for mask in range(1 << i):
                if any(mask & (1 << j) and lower[j] & ~mask for j in range(i)):
                    continue
                lower[i] = mask
                visit(i+1, word | (mask << (i * (i-1) // 2)))
            return
        if word in natural:
            return
        catalogue += 1
        fill_orbit(0, 0, 0)
        past = list(range(c)) + [c + row.bit_count() for row in lower]
        future = [n-i-1 for i in range(c)] + [
            sum((row >> j) & 1 for row in lower) for j in range(q)]
        root = sum(d << (4*i) for i, d in enumerate(sorted(past)[:depth]))
        totals = expected[root]
        maxima = future.count(0)
        twice_skew = sum(d*(d-1) - f*(f-1) for d, f in zip(past, future))
        if maxima == 1 and twice_skew < 0:
            return
        restored = int(maxima > 1 or twice_skew > 0)
        totals.update(Types=1+restored, Connected=1+restored, Restored=restored)

    visit(0, 0)
    assert catalogue == 2045 and len(natural) == 96428
    prefix = sum(i << (4*i) for i in range(c+1))
    mask = (1 << (4*(c+1))) - 1
    observed = defaultdict(Counter)
    for row in rows:
        root = row["Job"] & ((1 << (4*depth)) - 1)
        if root & mask == prefix:
            count = row["Count"]
            observed[root].update({f: count[f] for f in
                                   ("Types", "Connected", "Restored", "EqualDeck")})
    assert set(expected) == set(observed)
    for root in expected:
        assert observed[root] == expected[root], f"Chain prefix mismatch at {root:x}"
    print(f"Independently reconstructed {len(expected)} roots from all "
          f"{catalogue:,} seven-point orders above a chain of length {c}.")


def check(path, parent, partial):
    rows = list(records(path, partial))
    if not rows:
        raise ValueError("Empty checkpoint")
    first = rows[0]
    n, k, depth, version = (first[t] for t in ("N", "K", "Depth", "Version"))
    assert version in ("degree-prefix-2", "degree-prefix-3")
    roots = set(degrees(0, depth, 0, 0))
    parent_raw = Counter()
    if parent is not None:
        parent_total = 0
        for row in records(parent):
            assert row["N"] == n - 1 and row["Depth"] == depth
            root = row["Job"] & ((1 << (4 * depth)) - 1)
            parent_raw[root] += row["Count"]["Raw"]
            parent_total += row["Count"]["Types"]
        assert set(parent_raw) == roots and parent_total == TOTAL[n-1]
    expected = set()
    for root in roots:
        if version == "degree-prefix-2":
            # This preliminary enumerator used exactly the base depth
            # and stored those digits without an encoded length.
            expected.add(root)
            continue
        target = depth + sum(parent_raw[root] >= size
                             for size in (300000, 4000000, 24000000))
        target = min(n, target)
        last = root >> (4 * (depth - 1)) & 15
        for word in degrees(depth, target, last, root):
            expected.add((target << 56) | word)
    totals = Counter()
    engines = Counter()
    seen = set()
    for row in rows:
        assert (row["N"], row["K"], row["Depth"], row["Version"]) == (n, k, depth, version)
        job = row["Job"]
        assert job in expected and job not in seen
        seen.add(job)
        count = row["Count"]
        assert set(count) == set(COUNT_FIELDS)
        assert all(isinstance(v, int) and v >= 0 for v in count.values())
        assert count["Restored"] <= count["Types"] - count["Restored"] <= count["Kept"] <= count["Raw"]
        assert count["Connected"] <= count["Types"]
        assert count["Candidates"] >= count["Strong"] >= count["EqualDeck"]
        assert count["EqualDeck"] == count["Dual"] + count["Hits"]
        totals.update(count)
        engines[row.get("Classifier", "earlier untagged build")] += 1
    print(f"Checked {len(seen):,}/{len(expected):,} disjoint degree prefixes "
          f"from {len(roots):,} root prefixes.")
    print("Aggregate", dict(totals))
    print("Shard counts by directed card classifier", dict(engines))
    if seen == expected:
        assert totals["Types"] == TOTAL[n] and totals["Connected"] == CONNECTED[n]
        check_chain_prefix(rows, n, k, depth)
        digest = sha256()
        for row in sorted(rows, key=lambda item: item["Job"]):
            values = (row["Count"][field] for field in COUNT_FIELDS)
            digest.update(SHARD_RECORD.pack(row["Job"], *values))
        print("SHA256 of sorted shard identifiers and counts", digest.hexdigest())
        print(f"COMPLETE m={n} k={k} SHA256={sha256(checkpoint_bytes(path)).hexdigest()}")
    elif not partial:
        raise ValueError(f"Missing {len(expected-seen):,} shards")


if __name__ == "__main__":
    if not __debug__:
        raise RuntimeError("Enable assertions to audit a checkpoint")
    parser = ArgumentParser()
    parser.add_argument("checkpoint", type=Path)
    parser.add_argument("--parent", type=Path)
    parser.add_argument("--partial", action="store_true")
    args = parser.parse_args()
    check(args.checkpoint, args.parent, args.partial)
