"""Exact single-coordinate Poonen tests for a fixed pair over a bipartite graph."""
from collections import deque


def graph(left, right):
    return [3 | (1 << (i+2)) | (1 << (j+2+left))
            for i in range(left) for j in range(right)]


def proper_test_rows(n, pivot, basis):
    family = [s for s in range(1 << n)
              if not s >> pivot & 1 or any(s & b == b for b in basis)]
    return [2*sum(s >> j & 1 for s in family) - len(family) for j in range(n)]


def strict_three_by_four():
    n, blocks = 9, graph(3, 4)
    multipliers = [200, 200, 33, 33, 33, 2, 2, 2, 2]
    total = [0] * n
    for x, m in enumerate(multipliers):
        candidates = [7, 11, 19] if x < 2 else blocks
        basis = [b for b in candidates if b >> x & 1]
        assert all(not g >> x & 1 or any(b & g == b for b in basis) for g in blocks)
        for j, score in enumerate(proper_test_rows(n, x, basis)):
            total[j] += m * score
    assert total == [-12, -12, -4, -4, -4, -4, -4, -4, -4]
    return total


def two_by_many():
    for b in range(1, 8):
        n, triples, blocks = 4+b, [7, 11], graph(2, b)
        multipliers = [5*b, 5*b, 2*b, 2*b] + [1]*b
        total = [0] * n
        for x, m in enumerate(multipliers):
            family = triples if x < 4 else blocks
            basis = [g for g in family if g >> x & 1]
            for j, value in enumerate(proper_test_rows(n, x, basis)):
                total[j] += m * value
        scale = 1 << (b-1)
        assert total == [-b*scale]*2 + [-3*b*scale]*2 + [-13*scale]*b
    print("K2,b explicit separator through b = 7")



def boundary_prefix():
    triples = [7, 11, 19]
    multipliers = [6, 6, 1, 1, 1]
    for n in range(5, 13):
        generators = triples if n == 5 else graph(3, n-5)
        total = [0] * n
        for i, m in enumerate(multipliers):
            basis = [g for g in generators if g >> i & 1]
            for j, value in enumerate(proper_test_rows(n, i, basis)):
                total[j] += m * value
        expected = [0] * 5 if n == 5 else [-96, -96, -16, -16, -16] + [96]*(n-5)
        assert total == expected, (n, total)
    print("Five-point prefix equality and exact attachment rows through seven tail points")

class Flow:
    def __init__(self, n):
        self.adj = [{} for _ in range(n)]

    def add(self, u, v, capacity):
        self.adj[u][v] = self.adj[u].get(v, 0) + capacity
        self.adj[v].setdefault(u, 0)

    def maximum(self, source, sink):
        value = 0
        while True:
            parent = {source: source}
            queue = deque([source])
            while queue and sink not in parent:
                u = queue.popleft()
                for v, cap in self.adj[u].items():
                    if cap > 0 and v not in parent:
                        parent[v] = u
                        queue.append(v)
            if sink not in parent:
                return value
            amount, v = None, sink
            while v != source:
                u = parent[v]
                cap = self.adj[u][v]
                amount = cap if amount is None else min(amount, cap)
                v = u
            v = sink
            while v != source:
                u = parent[v]
                self.adj[u][v] -= amount
                self.adj[v][u] += amount
                v = u
            value += amount


def maximum_deficit(blocks, weights, x):
    n = len(weights)
    eligible = [s for s in range(1 << n) if s >> x & 1 and
                not any(g >> x & 1 and s & g == g for g in blocks)]
    index = {s: j for j, s in enumerate(eligible)}
    score = {s: sum(w if s >> i & 1 else -w for i, w in enumerate(weights)) for s in eligible}
    positive = sum(max(0, c) for c in score.values())
    source, sink = len(eligible), len(eligible)+1
    flow = Flow(sink+1)
    for s, j in index.items():
        c = score[s]
        if c > 0:
            flow.add(source, j, c)
        elif c < 0:
            flow.add(j, sink, -c)
        for i in range(n):
            if i != x and s >> i & 1:
                flow.add(j, index[s ^ (1 << i)], positive+1)
    return positive - flow.maximum(source, sink)


def weak_checks(a, b, w):
    # Each test containing the full cube away from pivot x omits a downward
    # closed collection of eligible sets. The maximum total signed share of
    # the omitted collection equals the maximum-closure objective above.
    vertices = range(2+a+b)
    maxima = [maximum_deficit(graph(a, b), w, x) for x in vertices]
    assert maxima == [0] * len(w)
    print(f"K{a},{b} maximal single-pivot deficits", maxima)


if __name__ == "__main__":
    two_by_many()
    boundary_prefix()
    print("K3,4 strict separator", strict_three_by_four())
    weak_checks(3, 5, [15, 15, 10, 10, 10, 8, 8, 8, 8, 8])
    weak_checks(4, 4, [3, 3, 2, 2, 2, 2, 2, 2, 2, 2])

