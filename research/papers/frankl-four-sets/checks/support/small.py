"""Integer branch and flow proofs of two small M1 obstructions."""

from collections import deque, Counter


def min_close(c, arcs, yes, no):
    """Minimum weight under current implications by residual augmenting paths."""
    n = len(c)
    s, t = n, n + 1
    graph = [dict() for _ in range(n + 2)]
    maximum = sum(-x for x in c if x < 0)

    def edge(i, j, cap):
        graph[i][j] = graph[i].get(j, 0) + cap
        graph[j].setdefault(i, 0)

    for x, cost in enumerate(c):
        if cost < 0:
            edge(s, x, -cost)
        if cost > 0:
            edge(x, t, cost)
    for i in sorted(yes):
        edge(s, i, maximum)
    for i in sorted(no):
        edge(i, t, maximum)
    for i, j in sorted(arcs):
        edge(i, j, maximum)
    original = [row.copy() for row in graph]
    flow = 0
    while flow < maximum:
        pred = {s: -1}
        q = deque([s])
        while q and t not in pred:
            u = q.popleft()
            for v, left in graph[u].items():
                if left and v not in pred:
                    pred[v] = u
                    q.append(v)
        if t not in pred:
            return set(pred) - {s}
        amount = maximum - flow
        x = t
        while x != s:
            amount = min(amount, graph[pred[x]][x])
            x = pred[x]
        x = t
        while x != s:
            u = pred[x]
            graph[u][x] -= amount
            graph[x][u] += amount
            x = u
        flow += amount
    # Validate every terminal flow independently of the augmenting-path choices.
    for u, edges in enumerate(graph):
        assert all(left >= 0 for left in edges.values())
        sent = {v: original[u][v] - left for v, left in edges.items()}
        assert all(amount == graph[v][u] - original[v][u] for v, amount in sent.items())
        assert sum(sent.values()) == (maximum if u == s else -maximum if u == t else 0)
    return None


def prove(g, w):
    # Weights from M. Liu's certificate index, relabeled as in README.md.
    cube = range(1 << len(w))
    c = [2 * sum(z for j, z in enumerate(w) if x >> j & 1) - sum(w) for x in cube]

    def visit(yes, no):
        arcs = {(i, i | j) for j in g | yes for i in cube if i | j != i}
        selected = min_close(c, arcs, yes, no)
        if selected is None:
            return 1
        assert yes <= selected and not no & selected and sum(c[x] for x in selected) < 0
        conflicts = Counter(x for x in selected for y in selected if x | y not in selected)
        assert conflicts, "found a stable negative-cost family"
        x = min(conflicts, key=lambda v: (-conflicts[v], v))
        assert x not in yes | no
        return 1 + visit(yes | {x}, no) + visit(yes, no | {x})

    return visit(set(), set())



def relabel(g, old_masks, old_weights, mapping, n):
    """Check the two M. Liu weight records against the stated target labels."""
    assert sorted(mapping) == list(range(1, 8))
    images = {sum(1 << (v-1) for j, v in enumerate(mapping) if e >> j & 1)
              for e in old_masks}
    assert images <= g and len(images) == 6
    out = [0]*7
    for v, value in zip(mapping, old_weights, strict=True):
        out[v-1] = value
    assert not any(out[n:]) and min(out[:n]) > 0
    return out[:n]


def check_m1():
    common = {t | y for t in (7, 11, 13) for y in (16, 32)}
    g1 = common | {15}
    g2 = common | {t | 64 for t in (7, 11, 13)}
    assert len(g1) == 7 and len(g2) == 9
    w1 = relabel(g1, [92, 106, 108, 114, 116, 120], [0, 8, 14, 15, 15, 16, 19],
                 [7, 5, 6, 2, 3, 4, 1], 6)
    w2 = relabel(g2, [90, 92, 105, 108, 113, 114], [8, 8, 8, 12, 12, 12, 15],
                 [5, 6, 7, 2, 3, 4, 1], 7)
    assert w1 == [19, 15, 15, 16, 8, 14] and w2 == [15, 12, 12, 12, 8, 8, 8]
    first = prove(g1, w1)
    second = prove(g2, w2)
    print(f"M1, two common plus interior: {first} branch nodes")
    print(f"M1, three common: {second} branch nodes")
    assert (first, second) == (143, 1687)
