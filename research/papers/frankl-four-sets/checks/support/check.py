"""Offline integer and rational replay for the joint support minima N(k,c)."""

from math import inf

if not __debug__:
    raise RuntimeError("Assertions must be active. Run python -B check.py.")

from charges import check_support, joint_eleven
from examples import check_local_examples, check_witnesses
from patterns import check_patterns
from small import check_m1


def finish(witnesses):
    """Combine verified exclusions and direct examples in both directions."""
    expected = {
        1: [4, 5],
        2: [5, 5, 6],
        3: [6, 6, 7, 8],
        4: [7, 7, 7, 8, 9],
        5: [11, 11, 12, inf, inf, inf],
        6: [15, 15, inf, inf, inf, inf, inf],
    }
    result = {}
    for k in range(1, 8):
        row = []
        for c in range(k+1):
            # At least k+3 labels extend any triple. Common leaves are exterior.
            least = max(k+3, 4+c)
            # On exactly 4+c labels only M1 can occur. Three common leaves
            # suffice there, as do two with the additional interior edge.
            if c >= 3 or (c == 2 and k >= 3):
                least = max(least, 5+c)
            if k >= 5:
                least = max(least, 11)    # five leaves, n <= 10
            if k >= 5 and c >= 2:
                least = max(least, 12)    # joint test, n <= 11
            if k >= 6:
                least = max(least, 15)    # six leaves, n <= 14
            # Ordinary and pooled pricing give (3k+2c)/21 of each triple cost.
            if 3*k + 2*c >= 21:
                least = inf
            attained = min((n for u, v, n in witnesses if u >= k and v >= c),
                           default=inf)
            assert least == attained, (k, c, least, attained)
            row.append(least)
        assert row == expected.get(k, [inf]*(k+1))
        result[k] = row
        print(f"N({k}, c), c=0..{k}:", " ".join(map(str, row)))
    assert 3*7 >= 21  # Every c >= 0 at every k >= 7.
    cutoffs = [min(k for k in result if result[k][0] > n) for n in range(16)]
    assert cutoffs == [1]*4 + [2, 3, 4] + [5]*4 + [6]*4 + [7]
    print("K(n), n=0..15:", " ".join(map(str, cutoffs)))
    print("K(n)=7 for all n >= 15. All N(k,c) are infinite for k >= 7.")


def main():
    print("1. Local patterns and pooled prices")
    check_patterns()
    print("2. Five leaves on ten labels")
    check_support(10, 5)
    print("3. Six leaves on fourteen labels")
    check_support(14, 6)
    print("4. Five leaves with two common on eleven labels")
    joint_eleven()
    print("5. Small M1 integer flow trees")
    check_m1()
    print("6. Direct tagged witnesses")
    witnesses = check_witnesses()
    print("7. Additional local-paper examples")
    check_local_examples()
    print("8. Minimum support and total-leaf cutoffs")
    finish(witnesses)
    print("PASS: all joint support certificates checked.")


if __name__ == "__main__":
    main()
