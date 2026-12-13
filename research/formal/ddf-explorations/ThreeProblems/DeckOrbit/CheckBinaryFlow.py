"""Check lifts of the regular Klein four on blocks of four ports over F2."""
from itertools import combinations


def supports_section(t):
    edges = list(combinations(range(t), 2))
    index = {e: j for j, e in enumerate(edges)}
    width = len(edges)
    rhs = 1 << (2 * width)
    pivots = {}

    def row(terms, target=0):
        mask = rhs if target else 0
        for term in terms:
            mask ^= 1 << term
        left = mask & (rhs - 1)
        while left:
            lead = left.bit_length() - 1
            if lead not in pivots:
                pivots[lead] = mask
                return True
            mask ^= pivots[lead]
            left = mask & (rhs - 1)
        return mask == 0

    def move(e, g):
        return index[tuple(sorted(x ^ g for x in e))]

    for g in [1, 2]:
        pos = 0 if g == 1 else width
        for i in range(t):
            if not row([pos + j for j, e in enumerate(edges) if i in e], i in [0, g]):
                return False
        for j, e in enumerate(edges):
            if not row([pos + j, pos + move(e, g)]):
                return False
    for j, e in enumerate(edges):
        if not row([j, move(e, 2), width + j, width + move(e, 1)]):
            return False
    return True


if __name__ == "__main__":
    for t in range(4, 69, 4):
        assert not supports_section(t)
        print(f"PASS t={t}: the two commuting involutions have no compatible order-two lifts")
