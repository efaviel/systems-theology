"""Build the maximal predecessor-set and relabeling witnesses for both catalogues."""
from functools import cache
from pathlib import Path
from struct import iter_unpack, pack
from time import perf_counter

from HigherChecks import canonical_orderings
from TrialChecks import permute, quotient_reps


@cache
def canonical_map(rows):
    """Return a canonical representative together with a vertex ordering attaining it."""
    return min((permute(rows, ordering), ordering) for ordering in canonical_orderings(rows))


def unpack(code, n):
    return tuple((code >> (j * (j - 1) // 2)) % (1 << j) for j in range(n))


def main():
    root = Path(__file__).resolve().parent / ".build"
    source = list(quotient_reps(7))
    for n in (8, 9):
        start = perf_counter()
        words = iter_unpack("<Q", (root / f"reps{n}.bin").read_bytes())
        target = [unpack(code, n) for code, in words]
        identity_index = {row: i for i, row in enumerate(target)}
        canonical_index = {}
        for i, row in enumerate(target):
            code, ordering = canonical_map(row)
            canonical_index[code] = i, ordering
        permutations = {}
        record_count = 0
        with (root / f"cert{n}.bin").open("wb") as output:
            for row in source:
                max_degree = max(mask.bit_count() for mask in row)
                records = []
                for past in range(1 << (n - 1)):
                    if past.bit_count() < max_degree:
                        continue
                    if any(col & ~past for j, col in enumerate(row) if past >> j & 1):
                        continue
                    extension = row + (past,)
                    target_index = identity_index.get(extension)
                    perm_index = 0
                    if target_index is None:
                        code, order_ext = canonical_map(extension)
                        target_index, order_target = canonical_index[code]
                        perm = tuple(order_target[order_ext.index(i)] for i in range(n))
                        assert permute(target[target_index], perm) == extension
                        perm_index = permutations.setdefault(perm, len(permutations) + 1)
                    records.append((past, target_index, perm_index))
                output.write(pack("<H", len(records)))
                for record in records:
                    output.write(pack("<BII", *record))
                record_count += len(records)
        with (root / f"perms{n}.bin").open("wb") as output:
            output.write(bytes(range(n)))
            for perm in permutations:
                output.write(bytes(perm))
        print("relabellings", n, "extensions", record_count, "permutations", len(permutations),
              "seconds", round(perf_counter() - start, 2), flush=True)
        canonical_map.cache_clear()
        source = target


if __name__ == "__main__":
    main()
