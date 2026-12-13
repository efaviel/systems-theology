"""Exhaust the 64 choices in F2 and check the products in its four lower bounds."""
from collections import Counter
from itertools import combinations, permutations, product

vertices = range(4)
pairs = list(combinations(vertices, 2))
order = {p: i for i, p in enumerate(pairs)}
choices = [sorted(set(vertices) - set(p)) for p in pairs]
# Coordinates of a, b, c, 1/c, 1/b, 1/a in multiplicative notation.
exponents = [(1, 0, 0), (0, 1, 0), (0, 0, 1), (0, 0, -1), (0, -1, 0), (-1, 0, 0)]


def index(i, j):
    return order[tuple(sorted((i, j)))]


def relabel(d, p):
    result = [None] * 6
    for (i, j), k in zip(pairs, d):
        result[index(p[i], p[j])] = p[k]
    return tuple(result)


def monomials(d):
    products = []
    for i, j, k, l in permutations(vertices):
        u, v = index(i, j), index(i, k)
        if d[u] == k and d[v] == l:
            products.append(tuple(x + y for x, y in zip(exponents[u], exponents[v])))
    return Counter(products)


def check():
    orbits = Counter(min(relabel(d, p) for p in permutations(vertices))
                     for d in product(*choices))
    ac, ab, bc = (1, 0, 1), (1, 1, 0), (0, 1, 1)
    a_b, a_c, b_c = (1, -1, 0), (1, 0, -1), (0, 1, -1)
    def inv(v):
        return tuple(-x for x in v)
    wanted = {
        "211000": (24, [ac, a_b, inv(a_b), inv(a_c)]),
        "211020": (8, [ac, inv(bc), inv(a_b)]),
        "211300": (24, [ac, inv(ac), a_b, inv(a_b)]),
        "211301": (8, [ac, inv(ab), b_c]),
    }
    if len(orbits) != 4 or sum(orbits.values()) != 64:
        raise ValueError("wrong orbit decomposition")
    for code, (size, terms) in wanted.items():
        d = tuple(map(int, code))
        if orbits[d] != size or Counter(terms) - monomials(d):
            raise ValueError((code, orbits[d], monomials(d)))
        total = tuple(sum(v) for v in zip(*terms))
        expected = (0, 0, 2) if code == "211000" else (0, 0, 0)
        if total != expected:
            raise ValueError((code, total))
        print(code, size, "PASS")
    print("PASS 64 directions, 4 orbits")


if __name__ == "__main__":
    check()
