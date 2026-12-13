"""Check exact row prices and strict Poonen separators on three affine line templates.

All computations are over integers or fractions. The proof of their affine
lifting and the classification of small restrictions is in the verdict file.
"""
from fractions import Fraction
from itertools import combinations, product
from math import comb


def require(condition, detail):
    if not condition:
        raise ValueError(detail)


def mask(points):
    return sum(1 << x for x in points)


def cut_separator(n, blocks, multipliers):
    """B_i contains every set omitting i and all supersets of a block containing i."""
    margins = [0] * n
    for i, coefficient in enumerate(multipliers):
        cut = [s for s in range(1 << n) if not s & (1 << i) or
               any(g & (1 << i) and (s & g) == g for g in blocks)]
        for j in range(n):
            margins[j] += coefficient * sum(1 if s & (1 << j) else -1 for s in cut)
    require(max(margins) < 0, (n, blocks, margins))
    return margins


def product_star(a, b, c, allowed=None):
    left = range(1, 1+a)
    right = range(1+a, 1+a+b)
    colors = range(1+a+b, 1+a+b+c)
    edges = [(i, j) for i, j in product(left, right)
             if allowed is None or allowed(i, j)]
    blocks = [(0, i, j, z) for (i, j), z in product(edges, colors)]
    cover = {}
    for i in left:
        adjacent = {j for h, j in edges if h == i}
        cover[i] = min((adjacent, set(colors)), key=len)
    for j in right:
        adjacent = {i for i, h in edges if h == j}
        cover[j] = min((adjacent, set(colors)), key=len)
    for z in colors:
        cover[z] = min((set(left), set(right)), key=len)
    return blocks, cover


def affine_incidence():
    all_points = list(product(range(3), repeat=2))
    points = [p for p in all_points if p != (0, 0)]
    lines = {tuple(sorted(((x+t*u) % 3, (y+t*v) % 3) for t in range(3)))
             for x, y in all_points for u, v in all_points if u or v}
    lines = sorted(lines)
    incidence = {(i+1, j+9) for i, p in enumerate(points)
                 for j, line in enumerate(lines) if p in line}
    require(len(lines) == 12 and len(incidence) == 32, "Affine plane parameters")
    for p, r in combinations(range(1, 9), 2):
        common = [j for j in range(9, 21) if (p, j) in incidence and (r, j) in incidence]
        require(len(common) == 1, "Incidence graph contains a four-cycle")
    return product_star(8, 12, 20, lambda a, b: (a, b) in incidence)


def check_prices(q, blocks, alpha, central_prices, expected):
    vertices = range(q)
    require(len({tuple(sorted(g)) for g in blocks}) == len(blocks), "Repeated block")
    demands = {}
    prices = {}
    for c in combinations(vertices, 2):
        if c[0] == 0:
            demands[c] = alpha
            prices[c] = central_prices[c[1]]
        else:
            demands[c] = Fraction(1)
            prices[c] = {0: alpha}
        require(all(x in vertices and p >= 0 for x, p in prices[c].items()), "Invalid price")
        require(sum(prices[c].values()) < 3, ("Budget", c))
    for g in blocks:
        require(len(set(g)) == 4 and min(g) == 0, ("Star", g))
        for c in combinations(sorted(g), 2):
            opposite = tuple(sorted(set(g) - set(c)))
            available = sum(prices[c].get(x, 0) for x in opposite)
            require(demands[opposite] <= demands[c] * available, ("Demand", g, c))
    coeff = Fraction(len(blocks), q*(q-1))
    require(coeff == expected, ("Coefficient", coeff, expected))
    print(f"{q} points, {len(blocks)} blocks, {6*len(blocks)} demands, coefficient {coeff}")


def main():
    alpha = Fraction(35, 12)
    star = [(0, *s) for s in combinations(range(1, 19), 3)]
    cost = {i: {j: Fraction(6, 35) for j in range(1, 19) if j != i} for i in range(1, 19)}
    check_prices(19, star, alpha, cost, Fraction(136, 57))
    alpha = Fraction(17, 6)
    for q, (blocks, cover), coefficient in [
        (31, product_star(8, 8, 14), Fraction(448,465)),
        (41, affine_incidence(), Fraction(16,41)),
    ]:
        cost = {i: {j: 1/alpha for j in row} for i, row in cover.items()}
        check_prices(q, blocks, alpha, cost, coefficient)
    p4, _ = product_star(2, 2, 2, lambda i, j: i == 1 or j == 3)
    examples = [
        ("five-star", 5, [(0, *s) for s in combinations(range(1, 5), 3)], [3,2,2,2,2]),
        ("six-pair", 6, [(0, 1, *s) for s in combinations(range(2, 6), 2)], [3,3,1,1,1,1]),
        ("seven-114", 7, product_star(1,1,4)[0], [2,2,2,1,1,1,1]),
        ("seven-123", 7, product_star(1,2,3)[0], [5,5,2,2,1,1,1]),
        ("seven-path", 7, p4, [11,6,3,6,3,4,4]),
        ("seven-two-lines", 7, [(0,1,2,3), (0,4,5,6)], [1]*7),
    ]
    for name, n, blocks, coeff in examples:
        print(name, cut_separator(n, [mask(g) for g in blocks], coeff))
    require(comb(18,3) == 816, "Star size")


if __name__ == "__main__":
    main()
