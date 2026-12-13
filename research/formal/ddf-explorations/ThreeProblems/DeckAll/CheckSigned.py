"""Verify the component and degree inequalities in Signed.tex using integer arithmetic."""

from bisect import bisect_right
from functools import cache
from math import comb, cos, factorial, floor, gcd, pi, prod, sin, sqrt
from pathlib import Path

SCALE = 1 << 60
GRID = [(0, 1)] + [
    (shift, width)
    for shift in (-.09, -.03, 0, .04, .11)
    for width in (.83, .92, .98, 1.03, 1.1, 1.17)
]


def require(test, message):
    if not test:
        raise AssertionError(message)


def upper(k):
    """An envelope of proved upper bounds on the INTERIOR size."""
    return min(3*k//2 + 3, 4*((k-5)//3) + 31, 5*((k-8)//4) + 66,
               8*(k//7) + 233)


@cache
def quantiles(count):
    # Numerical proposals only. Neither these quantiles nor their accuracy
    # occur in the inequality checked by exact_mass.
    values = []
    for i in range(count):
        target = pi*(i+.63)/(count+.26)
        low, high = 0., pi
        for _ in range(35):
            middle = (low+high)/2
            if middle-sin(middle)*cos(middle) < target:
                low = middle
            else:
                high = middle
        values.append(-cos((low+high)/2))
    return values


def propose(h, B, count, grid):
    shift, width = GRID[grid]
    radius = sqrt(count*(2*(B+h-1)-count))/2
    centre = (B-h+1)/2 + shift*radius
    nodes = [floor(centre + radius*width*q + .5) for q in quantiles(count)]
    for i in range(count):
        nodes[i] = max(nodes[i], nodes[i-1]+1 if i else 1)
    for i in reversed(range(count)):
        nodes[i] = min(nodes[i], nodes[i+1]-1 if i+1 < count else B)
    return nodes


@cache
def fact(n):
    return factorial(n)


def exact_mass(m, h, B, nodes):
    """An integer upper bound on 2^60 times the right side of inequality (4)."""
    require(nodes and nodes[0] >= 1 and nodes[-1] <= B, "node range")
    require(all(x < y for x, y in zip(nodes, nodes[1:])), "node order")
    numerator = SCALE*m*prod(nodes)
    denominator = fact(h)*fact(B)
    total = 0
    for b in nodes:
        multiple = numerator*fact(B-b)*fact(h+b-1)
        divisor = denominator*b*prod(abs(b-i) for i in nodes if i != b)
        total += (multiple+divisor-1)//divisor
    return total


def check_blocks():
    rows = []
    for line in Path(__file__).with_name("SignedBlocks.dat").read_text().splitlines():
        if line and not line.startswith("#"):
            rows.append(tuple(map(int, line.split())))
    next_k, current, next_s = 357, None, None
    maximum, maximum_row = 0, None
    for first, last, low, high, grid in rows:
        if current != (first,last):
            if current is not None:
                require(next_s == upper(current[1])-current[0], "previous s coverage")
            require(first == next_k and first <= last, "consecutive k coverage")
            current, next_k, next_s = (first,last), last+1, 2
            require(all(upper(k) <= upper(last) < 2*first for k in range(first,last+1)),
                    "size range")
        require(low == next_s and low <= high < upper(last)-first, "s coverage")
        next_s = high+1
        m = upper(last)
        B = m-2*high
        count = m-first-low+1
        require(0 <= grid < len(GRID) and 1 <= count <= B, "grid arguments")
        nodes = propose(high, B, count, grid)
        bound = exact_mass(m, high, B, nodes)
        require(bound < SCALE, f"mass at {first},{last},{low},{high}")
        if bound > maximum:
            maximum, maximum_row = bound, (first,last,low,high)
    require(next_k == 2213 and next_s == upper(current[1])-current[0], "coverage end")
    print(f"PASS {len(rows)} rectangles, k=357..2212, max {maximum}/{SCALE} at {maximum_row}")


def check_endpoint_degrees():
    for k in range(19,64):
        m = 3*k//2+3
        degree, mult, norm = m-4, k-1, m*m//2
        require(mult > degree or comb(degree+mult,mult) > norm**2*comb(degree,mult),
                f"degree test at k={k}")
    print("PASS degree sums on comparisons, k=19..63")


def separated(degree, mult, norm):
    return mult > degree or comb(degree+mult,mult) > norm**2*comb(degree,mult)


def check_antichains():
    for k in range(147, 265):
        m, mult = upper(k), k+1
        require(separated(m-2,k-1,m*(m-1)), "interval polynomial")
        total, width = 0, 0
        while total <= m-1:
            width += 1
            total += 3*width*sum(gcd(j,width) == 1 for j in range(1,width+1))
        require(separated((m-1)*width,k,2*m), "joint degree polynomial")
        card_counts = [comb(t,k) for t in range(k,m+1)]
        for t in range(k,m+1):
            possible = card_counts[t-k]*(1 << (m-t))
            largest = k+bisect_right(card_counts,possible)-1
            norm = 2*3**(m-t)
            require(mult > largest or
                    comb(largest+mult,mult) > norm**2*comb(largest,mult),
                    f"antichain test at {k},{t}")
    print("PASS antichain, interval, and joint degree inequalities, k=147..264")


def check_anchors():
    for k in range(23,64):
        m = 3*k//2+3
        require(separated(m-2,k-1,m*(m-1)), "bounded component test")
    for k, m, largest in ((60,93,5), (147,219,13)):
        for a in range(2,largest+1):
            require(separated(m-a,k-a+1,2*comb(m,a)), "extremal points test")
    print("PASS bounded components, k=23..63, and both extremal examples")


if __name__ == "__main__":
    check_endpoint_degrees()
    check_antichains()
    check_anchors()
    check_blocks()
