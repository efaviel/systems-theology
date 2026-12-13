"""Generate one-block extension certificates for the nine-point catalogues.

The rejection test compares block intersection counts with the preceding
layer. Each retained extension supplies an explicit point permutation. Lean
checks the tabulated data and all branches independently.
"""
from collections import defaultdict
from pathlib import Path
import sys

HERE = Path(__file__).resolve().parent
SOURCE = HERE.parent / "FCExact" / ".build"
BLOCKS = [i for i in range(512) if i.bit_count() == 4]
WEIGHT = [32**i.bit_count() for i in range(512)]
NAMES = {13: "o9newA.txt", 14: "o9_14.txt", 15: "o9_15.txt", 16: "o9_16.txt"}


def read(k):
    rows = []
    for s in (SOURCE / NAMES[k]).read_text().splitlines():
        n, *a = map(int, s.split())
        assert k == n == len(a) == len(set(a))
        assert set(a) <= set(BLOCKS)
        rows.append(tuple(a))
    return rows


def code(a):
    return sum(sum(WEIGHT[x & y] for x in a)**2 for y in a)


def degree(a):
    return sum(32**sum(x >> i & 1 for x in a) for i in range(9))


def refined(a):
    first = code(a)
    if first != 19885063143424:
        return first
    t = {x: sum(WEIGHT[x & y] for y in a) for x in a}
    return sum(sum(WEIGHT[x & y]*t[x] for x in a)**2 for y in a)


def permutation(a, b):
    d = lambda F, i: sum(x >> i & 1 for x in F)
    matching = [{j for j in range(9) if d(a, i) == d(b, j)} for i in range(9)]
    order = sorted(range(9), key=lambda i: len(matching[i]))
    used = [False]*9
    p = [-1]*9

    def search(depth, left, right):
        if depth == 9:
            return tuple(p)
        i = order[depth]
        for j in matching[i]:
            if used[j]:
                continue
            p[i] = j
            used[j] = True
            lv = [old | ((x >> i & 1) << depth) for old, x in zip(left, a)]
            rv = [old | ((x >> j & 1) << depth) for old, x in zip(right, b)]
            if sorted(lv) == sorted(rv):
                q = search(depth+1, lv, rv)
                if q is not None:
                    return q
            used[j] = False
        return None

    p = search(0, [0]*len(a), [0]*len(b))
    if p is not None:
        image = lambda s: sum(1 << j for i,j in enumerate(p) if s >> i & 1)
        assert set(map(image,a)) == set(b)
    return p


def list_nat(A):
    return "[" + ",".join(map(str, A)) + "]"


def data(k):
    A = read(k)
    keep = ",\n  ".join(map(list_nat, A))
    codes = ",".join(map(str, sorted(set(map(code, A)))))
    return f"""
def keep{k} : Array (List Nat) := #[{keep}]
def codes{k} : Array Nat := #[{codes}]
"""


def row_cases(A, allowed, keep, value):
    packed, maps = 0, []
    for i, g in enumerate(BLOCKS):
        if g in A:
            continue
        for j, b in enumerate(A):
            if value((g,*A[:j],*A[j+1:])) not in allowed:
                packed += j * 16**i
                break
        else:
            A1 = (g,*A)
            for k, B in keep[code(A1)]:
                p = permutation(A1, B)
                if p is not None:
                    digits = sum(x << (4*i) for i,x in enumerate(p))
                    maps.append(512 + k + 65536*digits)
                    packed += 15 * 16**i
                    break
            else:
                raise ValueError(("unresolved extension", A, g))
    return f"({packed},{list_nat(maps)})", len(maps)


def main():
    k = int(sys.argv[1])
    rows = read(k)
    patterns = read(k+1)
    keep = defaultdict(list)
    for j, B in enumerate(patterns):
        keep[code(B)].append((j,B))
    value = {13: refined, 14: code, 15: degree}[k]
    keys = set(map(value, rows))
    out = []
    total = 0
    for A in rows:
        record, n = row_cases(A, keys, keep, value)
        out.append(record)
        total += n
    print(k, "parents", len(rows), "explicit permutations", total)

    (HERE/".build"/f"cases{k}.txt").write_text("\n".join(out), encoding="ascii")


if __name__ == "__main__":
    main()