"""Finite structural audits for Signed.tex. Requires only the Python standard library."""

from collections import Counter
from itertools import combinations

from SecondTrial import allorders, deck, induced, invariants, members, reverse, strict


def require(test, name):
    if not test:
        raise AssertionError(name)


def parts(order):
    past = reverse(order)
    unseen = (1 << len(order)) - 1
    while unseen:
        component = fringe = unseen & -unseen
        while fringe:
            bit = fringe & -fringe
            vertex = bit.bit_length()-1
            new = (order[vertex] | past[vertex]) & ~component
            fringe = (fringe ^ bit) | new
            component |= new
        unseen ^= component
        yield component


def test_extrema():
    total = 0
    for orders in allorders(6):
        for order in orders:
            past, n = reverse(order), len(order)
            actual = []
            for comp in parts(order):
                if comp.bit_count() == 1:
                    continue
                minima = sum(1 << v for v in members(comp) if not (past[v] & comp))
                maxima = sum(1 << v for v in members(comp) if not (order[v] & comp))
                actual.append((minima,maxima,comp))
            reported = []
            for anchors in range(1,(1 << n)):
                if anchors.bit_count() < 2:
                    continue
                card = induced(order,anchors)
                if len(tuple(parts(card))) != 1:
                    continue
                low = sum(1 << v for v in members(anchors) if not (past[v] & anchors))
                high = sum(1 << v for v in members(anchors) if not (order[v] & anchors))
                if low | high != anchors or low & high:
                    continue
                up, down = low, high
                for v in members(low):
                    up |= order[v]
                for v in members(high):
                    down |= past[v]
                if up == down:
                    reported.append((low,high,up))
            require(set(actual) == set(reported), "extremal anchor components")
            total += 1
    print(f"PASS exact extremal-anchor classification in all {total} orders on 1..6 points")


def test_equality_cases():
    results = Counter()
    for left,right in ((3,4),(4,4)):
        full = (1 << right)-1
        for bits in range(1 << (left*right)):
            rows = [(bits >> (i*right)) & full for i in range(left)]
            dl = [z.bit_count() for z in rows]
            du = [sum((z >> j) & 1 for z in rows) for j in range(right)]
            if min(dl) == 0 or min(du) == 0:
                continue
            if min(dl)+max(dl) != right or min(du)+max(du) != left:
                continue
            order = tuple(z << left for z in rows)+(0,)*right
            comp = tuple(parts(order))
            if len(comp) <= 1:
                continue
            require(len(comp) == 2,"two equality components")
            complete = []
            for c in comp:
                lr = tuple(i for i in members(c) if i < left)
                mask = c >> left
                complete.append(all(rows[i] == mask for i in lr))
            if all(complete):
                results["complete"] += 1
                continue
            require(sum(complete) == 1, "one complete component")
            require(any(rows[i] >> j & 1 for i in range(left) for j in range(right)
                        if dl[i] == min(dl) and du[j] == min(du)), "minimum endpoints")
            require(all(rows[i] >> j & 1 for i in range(left) for j in range(right)
                        if dl[i] == max(dl) and du[j] == max(du)),
                    "no minimum endpoints in the complement")
            star = tuple((full ^ z) << left for z in rows)+(0,)*right
            require(len(tuple(parts(star))) == 1, "complement connected")
            results["noncomplete"] += 1
    print(f"PASS all 3-by-4 and 4-by-4 incidences, equality cases {dict(results)}")


def face_graph(t, bit, length):
    full = (1 << t)-1
    graph = {}
    port = lambda i: ("f",1 << i,0)
    for mask in range(1,full+1):
        choices = (bit,) if mask == full else ((0,) if mask.bit_count() == 1 else (0,1))
        for signature in choices:
            graph[("f",mask,signature)] = set()
    def add_edge(x,y):
        graph[x].add(y)
        graph[y].add(x)
    for x in tuple(graph):
        _,mask,sign = x
        for i in members(mask):
            old_bit = sign ^ ((mask & ((1 << i)-1)).bit_count() & 1)
            child = ("f",mask ^ (1 << i),old_bit)
            if child in graph:
                add_edge(x,child)
    for i in range(t):
        x = port(i)
        for d in range(1,length+i):
            y = ("p",i,d)
            graph[y] = set()
            add_edge(x,y)
            x = y
    return graph


def test_faces():
    checked = 0
    for t in (4,5):
        for length in (2,5):
            A, B = (face_graph(t,e,length) for e in (0,1))
            require(len(A) == 2**(t+1)-3+t*(length-2)+t*(t-1)//2, "unfolded size")
            require(all((x[0] == "f") == (len(neighbors) >= 3)
                        for x,neighbors in A.items()), "unfolded branches")
            for i,j in combinations(range(t),2):
                def swap(mask):
                    different = ((mask >> i) ^ (mask >> j)) & 1
                    return mask ^ (((1 << i) | (1 << j)) if different else 0)
                def signed(x):
                    if x[0] == "p":
                        return (x[0],j if x[1] == i else i if x[1] == j else x[1],x[2])
                    support = list(members(x[1]))
                    labels = [j if u == i else i if u == j else u for u in support]
                    flip = sum(a > b for a,b in combinations(labels,2)) & 1
                    return ("f",swap(x[1]),x[2] ^ flip)
                def rank(x):
                    return x[1].bit_count() if x[0] == "f" else 0
                def check(keep,move):
                    selected = {x for x in A if keep(x)}
                    f = {x:signed(x) if move(x) else x for x in selected}
                    require(len(set(f.values())) == len(selected) and all(y in B for y in f.values()),
                            "signed bijection")
                    targets = set(f.values())
                    for x in selected:
                        require({f[y] for y in A[x] if y in selected} == B[f[x]] & targets,
                                "all restricted signed edges")
                for d in range(length):
                    def keep(x):
                        if x[0] == "p":
                            return x[1] not in (i,j) or x[2] != d
                        return d != 0 or rank(x) != 1 or x[1] not in (1 << i,1 << j)
                    check(keep,lambda x: x[0] == "f" or x[2] < d)
                    checked += 1
                check(lambda x: rank(x) != 2 or all(y[1] not in (1 << i,1 << j)
                      for y in A[x] if rank(y) == 1), lambda x: rank(x) >= 2)
                checked += 1
                for r in range(3,t):
                    check(lambda x: rank(x) != r or not x[1] & ((1 << i) | (1 << j)),
                          lambda x: rank(x) > r)
                    checked += 1
                check(lambda x: rank(x) != t,lambda x: False)
                checked += 1
    print(f"PASS {checked} full restricted-graph signed maps for four and five ports")


def test_rotation():
    P = (208,96,64,128,128,0,0,0)
    Q = (208,160,64,64,128,0,0,0)
    require(invariants(P) == invariants(Q) and deck(P,4) == deck(Q,4),
            "original five profiles and four-deck")
    counts = []
    for order in (P,Q):
        n = len(order)
        past = reverse(order)
        minimal = {i for i in range(n) if past[i] == 0}
        rotated = tuple(sum(1 << j for j in range(n)
                            if ((i in minimal) == (j in minimal) and (order[i] >> j) & 1)
                            or (i not in minimal and j in minimal and not ((order[j] >> i) & 1)))
                        for i in range(n))
        require(strict(rotated), "rotation transitivity")
        counts.append(deck(rotated,4)[(0,0,0,4)])
    require(counts == [18,16], "one-comparison four-cards")
    print("PASS minimal-element rotation gives 18 versus 16 one-comparison four-cards")


if __name__ == "__main__":
    test_extrema()
    test_equality_cases()
    test_faces()
    test_rotation()
