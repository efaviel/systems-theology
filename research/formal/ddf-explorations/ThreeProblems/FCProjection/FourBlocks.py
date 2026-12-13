"""Integer proof for all families of four distinct quadruples.

An incidence signature is a subset of the four generator labels. Its count
is the number of points having exactly that signature. Set N=16, padding
smaller supports by isolated points. No search engine or external data is used.
"""
from itertools import combinations, permutations


N = 16
MULTIPLE = tuple(s for s in range(1, 16) if s.bit_count() >= 2)
PERMUTATIONS = tuple(permutations(range(4)))
WEIGHTS = (1, 1, 2, 3, 5)


def signature_rows(k=0, remaining=(4, 4, 4, 4), signatures=()):
    if k == len(MULTIPLE):
        singles = tuple(1 << i for i in range(4) for _ in range(remaining[i]))
        active = signatures + singles
        assert len(active) <= N
        yield tuple(sorted(active + (0,) * (N-len(active))))
        return
    s = MULTIPLE[k]
    hit = tuple(i for i in range(4) if s >> i & 1)
    for count in range(min(remaining[i] for i in hit) + 1):
        rest = tuple(v - (count if i in hit else 0) for i, v in enumerate(remaining))
        yield from signature_rows(k + 1, rest, signatures + (s,)*count)


def margins(signatures, blocks):
    weights = [WEIGHTS[s.bit_count()] for s in signatures]
    out = [-w * (1 << (N-1)) for w in weights]
    for k in range(1, len(blocks)+1):
        for selected in combinations(blocks,k):
            union = 0
            common = (1 << N) - 1
            for g in selected:
                union |= g
                common &= g
            coefficient = sum(w for i, w in enumerate(weights) if common >> i & 1)
            coefficient *= (1 << (N - union.bit_count())) * (1 if k % 2 else -1)
            for j in range(N):
                if union >> j & 1:
                    out[j] += coefficient
    return out


def main():
    changes = [tuple(sum(1 << p[i] for i in range(4) if s >> i & 1) for s in range(16))
               for p in PERMUTATIONS]
    for m in range(5):
        rows = 0
        classes = set()
        worst = None
        for signatures in signature_rows(remaining=(4,)*m + (0,)*(4-m)):
            blocks = [sum(1 << j for j, s in enumerate(signatures) if s >> i & 1)
                      for i in range(m)]
            if len(set(blocks)) != m:
                continue
            assert all(g.bit_count() == 4 for g in blocks)
            row_max = max(margins(signatures, blocks))
            assert row_max < 0, (signatures, blocks, row_max)
            rows += 1
            worst = max(worst, row_max) if worst is not None else row_max
            classes.add(min(tuple(sorted(p[s] for s in signatures)) for p in changes))
        assert worst is not None
        if m == 4:
            assert (rows, len(classes), worst) == (3642, 278, -768)
        print(f"{m} blocks: {rows} ordered types, {len(classes)} isomorphism types, maximum margin {worst}.")



if __name__ == "__main__":
    main()

