"""Check the three distinguishing induced suborders of the folded construction.

The paper proof in FamilyBarrier.txt excludes every embedding into the opposite
order. This script checks the degree and labeling steps from relabeled adjacency
lists. It tests every omitted port on the one-arm cards and the additional even
stratum at t=16 on the combined cards.
"""

from collections import Counter
from math import comb
from random import Random

from CheckFolded import Folded, distance, recover


def relabel_subset(graph, keep, seed):
    vertices = sorted(keep)
    Random(seed).shuffle(vertices)
    index = {v: i for i, v in enumerate(vertices)}
    adj = {index[v]: {index[w] for w in graph.adj[v] & keep} for v in vertices}
    side = {index[v]: graph.side[v] for v in vertices}
    sizes = Counter(side.values())
    assert min(sizes.values()) >= 2
    for x in adj:
        assert sizes[1 - side[x]] > len(adj[x])
    return adj, side


def middle_card(graph, kept, seed):
    t, L = graph.t, graph.L
    middle = {x for x in graph.adj if x[0] == 'F' and x[1].bit_count() == t // 2}
    keep = graph.adj.keys() - (middle - {kept})
    assert len(middle) == comb(t, t // 2)
    assert len(keep) == len(graph.adj) - comb(t, t // 2) + 1
    adj, side = relabel_subset(graph, keep, seed)

    # In any embedding of this card all odd-colored points in the host are used.
    assert sum(side.values()) == sum(graph.side.values())
    rank_two = {x for x in adj if side[x] == 0 and len(adj[x]) == t - 1}
    assert len(rank_two) == t * (t - 1)
    ports = {x for x in adj if side[x] == 1 and len(adj[x] & rank_two) == t - 1}
    assert len(ports) == t
    rank = {x: 2 for x in rank_two}
    rank.update({x: 1 for x in ports})
    for r in range(3, t // 2 + 1):
        frontier = {x for x, rx in rank.items() if rx == r - 1}
        found = {v for x in frontier for v in adj[x] if v not in rank}
        rank.update({v: r for v in found})
        assert len(found) == (1 if r == t // 2 else 2 * comb(t, r))
    core = set(rank)
    assert len(core) == (1 << t) - t - 2 - comb(t, t // 2) + 1
    # The truncated witness has a different degree threshold from the original graph.
    recovered = recover_with_core(adj, t, L, core, ports)
    assert recovered == graph.eps


def recover_with_core(adj, t, L, core, ports):
    from CheckFolded import codes, labels, prefixes
    from itertools import permutations
    depth = distance(adj, core, set(adj))
    hubs = sorted(x for x in adj if depth[x] == L)
    words = codes(t)
    for order in permutations(hubs):
        mask = {}
        for p in ports:
            x = p
            for d in range(1, L):
                x, = [y for y in adj[x] if depth[y] == d]
            mask[p] = sum(1 << j for j, y in enumerate(order) if y in adj[x])
        if sorted(mask.values()) == words:
            break
    else:
        raise AssertionError("Cannot identify port words")
    face = {p: (1 << words.index(mask[p]), 0) for p in ports}
    rank = {x: d + 1 for x, d in distance(adj, ports, core).items()}

    def children(x):
        return [y for y in adj[x] & core if rank[y] == rank[x] - 1]

    def sign_from_children(s, children_of_x):
        bits = set()
        for v in children_of_x:
            child, bit = face[v]
            i, = labels(child ^ s)
            bits.add(bit ^ prefixes(s, i))
        bit, = bits
        return bit

    triples = {x: sum({face[z][0] for y in children(x) for z in children(y)})
               for x in rank if rank[x] == 3}
    for x in rank:
        if rank[x] == 2:
            support = (1 << t) - 1
            for y in adj[x] & triples.keys():
                support &= triples[y]
            face[x] = support, sign_from_children(support, children(x))
    for r in range(3, t // 2):
        for x, rx in rank.items():
            if rx == r:
                support = 0
                for y in children(x):
                    support |= face[y][0]
                face[x] = support, sign_from_children(support, children(x))
    top, = [x for x, r in rank.items() if r == t // 2]
    support = 0
    for y in children(top):
        if face[y][0] & 1:
            support |= face[y][0]
    assert support.bit_count() == t // 2
    complement = ((1 << t) - 1) ^ support
    first = sign_from_children(support, [y for y in children(top) if face[y][0] & support])
    second = sign_from_children(complement, [y for y in children(top) if face[y][0] & complement])
    return first ^ second ^ (sum(labels(support)) & 1)


def arm_card(graph, i, seed):
    t, L = graph.t, graph.L
    keep = graph.adj.keys() - {graph.slot(d, i) for d in range(L)}
    adj, side = relabel_subset(graph, keep, seed)
    assert len(adj) == len(graph.adj) - L
    core = {x for x in adj if len(adj[x]) >= t - 2}
    assert len(core) == (1 << t) - t - 3
    low = {x for x in core if len(adj[x] & core) == t - 2}
    assert len(low) == t - 1
    # Joining exactly those damaged rank-two faces reconstructs the omitted port.
    p = len(adj)
    adj[p] = set(low)
    for x in low:
        adj[x].add(p)
    core.add(p)
    old_ports = {x for x in core if len(adj[x] & core) == t - 1 and
                 all(len(adj[y] & core) == t - 1 for y in adj[x] & core)}
    assert len(old_ports) == t and p in old_ports
    depth = distance(adj, core, set(adj))
    hubs = [x for x in adj if depth[x] == L]
    assert len(hubs) == graph.m
    for d in range(1, L):
        x = len(adj)
        adj[x] = {p}
        adj[p].add(x)
        p = x
    # Each coordinate is one in exactly t/2 words.
    for x in hubs:
        if len(adj[x]) == t // 2 - 1:
            adj[x].add(p)
            adj[p].add(x)
        else:
            assert len(adj[x]) == t // 2
    assert recover(adj, t, L) == graph.eps


def combined_card(graph, arm, root, seed):
    from itertools import permutations
    from CheckFolded import codes, labels, prefixes
    t, q, L = graph.t, graph.t // 2, graph.L
    anchored = {root}
    for mask in (root[1], graph.full ^ root[1]):
        word = list(labels(mask))
        for r in range(4, q):
            for start in range(q - r + 1):
                support = sum(1 << i for i in word[start:start+r])
                anchored.update([('F', support, 0), ('F', support, 1)])
    gone = {x for x in graph.adj if x[0] == 'F' and x[1].bit_count() % 4 == q % 4 and
            x[1].bit_count() > 2 and x not in anchored}
    predicted = ((1 << (t - 2)) + (1 << (q - 1)) - 2 * (q % 4 == 0)
                 - t * (t - 1) * (q % 4 == 2)
                 - 4 * sum(q - r + 1 for r in range(4, q) if r % 4 == q % 4) - 1)
    assert len(gone) == predicted
    gone.update(graph.slot(d, arm) for d in range(L))
    adj, side = relabel_subset(graph, graph.adj.keys() - gone, seed)
    even = {x for x in adj if side[x] == 0 and len(adj[x]) >= t - 2}
    odd = {x for x in adj if side[x] == 1 and len(adj[x] & even) >= 2}
    assert len(odd) == (1 << (t - 1)) - t - 1
    core = even | odd
    damaged = {x for x in even if len(adj[x] & odd) == t - 2}
    assert len(damaged) == t - 1
    port = len(adj)
    adj[port] = set(damaged)
    for x in damaged:
        adj[x].add(port)
    odd.add(port)
    core.add(port)
    rank_two = {x for x in even if len(adj[x] & odd) == t - 1}
    assert len(rank_two) == t * (t - 1)
    ports = {x for x in odd if len(adj[x] & rank_two) == t - 1}
    rank_three = {x for x in odd if len(adj[x] & rank_two) == 3}
    assert len(ports) == t and len(rank_three) == 2 * comb(t, 3)
    depth = distance(adj, core, set(adj))
    hubs = sorted(x for x,v in depth.items() if v == L)
    assert len(hubs) == graph.m
    words = codes(t)
    tips = {}
    for p in ports - {port}:
        x = p
        for d in range(1, L):
            x, = [y for y in adj[x] if depth[y] == d]
        tips[p] = x
    for order in permutations(hubs):
        named = {p: sum(1 << j for j, z in enumerate(order) if z in adj[x])
                 for p, x in tips.items()}
        named[port] = sum(1 << j for j, z in enumerate(order) if len(adj[z]) == q - 1)
        if sorted(named.values()) == words:
            break
    else:
        raise AssertionError("Cannot reconstruct code of missing port")
    face = {p: (1 << words.index(named[p]), 0) for p in ports}
    triples = {x: sum({face[z][0] for y in adj[x] & rank_two for z in adj[y] & ports})
               for x in rank_three}
    for x in rank_two:
        support = graph.full
        for y in adj[x] & rank_three:
            support &= triples[y]
        child, = adj[x] & ports
        i, = labels(support ^ face[child][0])
        face[x] = support, prefixes(support, i)
    for x in rank_three:
        support = triples[x]
        bits = {face[y][1] ^ prefixes(support, (support ^ face[y][0]).bit_length() - 1)
                for y in adj[x] & rank_two}
        bit, = bits
        face[x] = support, bit
    nodes = {v: x for x, v in face.items()}
    assert len(nodes) == len(face)
    last = {}
    for r in range(4, q + 1):
        for s in range(1, graph.full):
            if s.bit_count() != r:
                continue
            for b in (0, 1):
                down = [nodes[(s ^ (1 << i), b ^ prefixes(s,i))] for i in labels(s)
                        if (s ^ (1 << i), b ^ prefixes(s,i)) in nodes]
                if len(down) < 2:
                    continue
                common = adj[down[0]] & adj[down[1]] & core
                if common:
                    x, = common
                    nodes[s, b] = x
                    if r == q:
                        last.setdefault(x, []).append((s,b))
    states, = last.values()
    (s,b), (c,h) = states
    assert s ^ c == graph.full
    assert b ^ h ^ (sum(labels(s)) & 1) == graph.eps
    return predicted


def run():
    counts = Counter()
    for t, L in [(8, 1), (8, 2), (8, 4), (12, 2)]:
        for eps in (0, 1):
            graph = Folded(t, L, eps)
            middle = sorted(x for x in graph.adj if x[0] == 'F' and x[1].bit_count() == t // 2)
            for selected in (middle[0], middle[-1]):
                middle_card(graph, selected, t + 5 * eps)
                deleted = combined_card(graph, (3 * eps + 1) % t, selected, 77 + eps)
                counts['combined'] += 1
                counts['single middle'] += 1
            for i in range(t):
                arm_card(graph, i, 21 + i)
                counts['deleted arm'] += 1
        print(f't={t} L={L} M={comb(t,t//2)} E={deleted} PASS', flush=True)
    # The first parameter with a nonempty extra removed rank below the middle.
    for eps in (0, 1):
        graph = Folded(16, 1, eps)
        root = ('F', (1 << 8) - 1, eps)
        deleted = combined_card(graph, 5, root, 88 + eps)
        counts['combined'] += 1
    print(f't=16 L=1 E={deleted} PASS', flush=True)
    print(dict(counts), flush=True)


if __name__ == '__main__':
    run()
