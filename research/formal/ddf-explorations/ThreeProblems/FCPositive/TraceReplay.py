"""Replay the exported signed augmenting paths without invoking a flow solver."""
import argparse
import gzip
import json
from functools import lru_cache
from pathlib import Path

def require(test, message):
    if not test:
        raise ValueError(message)

def check(data, prices=None):
    n = data["n"]
    require(type(n) == int and 0 < n <= 10, "ground size")
    size = 1 << n
    source, sink = size, size+1
    weights = data["weights"]
    family = frozenset(data["family"])
    require(all(type(m) == int and 0 <= m < size for m in family), "generator")
    require(len(weights) == n and all(type(w) == int and w >= 0 for w in weights)
            and sum(weights) > 0, "weights")

    # Verify listed permutations before using any of their images.
    perms = []
    for p in data["permutations"]:
        require(sorted(p) == list(range(n)), "non-bijective permutation")
        require(all(weights[i] == weights[j] for i, j in enumerate(p)), "weight symmetry")
        images = [0] * size
        for s in range(1,size):
            b = s & -s
            images[s] = images[s^b] | (1 << p[b.bit_length()-1])
        require({images[a] for a in family} == family, "family symmetry")
        perms.append(images)
    require(any(p == list(range(size)) for p in perms), "missing identity")

    if prices is None:
        q = [sum(w if s >> i & 1 else -w for i,w in enumerate(weights)) for s in range(size)]
    else:
        q = tuple(prices)
        require(len(q) == size and all(type(v) == int for v in q), "signed prices")
        require(all(q[s] == q[p[s]] for p in perms for s in range(size)), "price symmetry")
    target = sum(-v for v in q if v < 0)
    @lru_cache(maxsize=None)
    def arc(key):
        tag, x = divmod(key, size)
        if tag == 0:
            return source, x, max(0,-q[x]), 0, x
        if tag == 1:
            return x, sink, max(0,q[x]), 1, x
        if tag == 2:
            return source, x, None, 2, x
        if tag == 3:
            return x, sink, None, 3, x
        s = tag-4
        require(s < size, "bad implication reference")
        return s, s|x, None, 4, x

    flow = {}
    history = []
    nodes = iter(data["nodes"])
    node_count = path_count = ref_count = 0

    def visit(yes,no,group,value,depth):
        nonlocal node_count, path_count, ref_count
        node = next(nodes, None)
        require(node is not None and len(node)==2, "missing certificate node")
        node_count += 1
        token, paths = node
        require(type(token) == int and 0 <= token <= size and depth <= size, "bad token")
        mark = len(history)
        for path in paths:
            path_count += 1
            amount, *refs = path
            require(type(amount) == int and amount > 0, "path amount")
            here = source
            for ref in refs:
                require(type(ref) == int and ref != 0, "invalid arc reference")
                ref_count += 1
                key = abs(ref) - 1
                u,v,cap,tag,witness = arc(key)
                if tag == 2:
                    require(witness in yes, "unjustified force from source")
                elif tag == 3:
                    require(witness in no, "unjustified force to sink")
                elif tag == 4:
                    require(witness in family or witness in yes, "unjustified implication")
                if ref < 0:
                    u,v = v,u
                require(here == u, "disconnected augmenting path")
                here = v
                old = flow.get(key,0)
                new = old + (amount if ref > 0 else -amount)
                require(new >= 0 and (cap is None or new <= cap), "residual capacity")
                history.append((key,old))
                flow[key] = new
            require(here == sink, "unfinished augmenting path")
            value += amount
        if token == 0:
            require(value >= target, "negative uncovered share at leaf")
        else:
            s = token - 1
            orbit = frozenset(p[s] for p in group)
            require(s in orbit, "split orbit omits its representative")
            visit(yes | {s}, no, [p for p in group if p[s] == s], value, depth+1)
            visit(yes, no | orbit, [p for p in group if all(p[t] in orbit for t in orbit)],
                  value, depth+1)
        while len(history) > mark:
            key,old = history.pop()
            flow[key] = old
    visit(set(),set(),perms,0,0)
    require(next(nodes,None) is None, "trailing tree nodes")
    return node_count, path_count, ref_count

def main():
    p = argparse.ArgumentParser()
    p.add_argument("trace", type=Path, nargs="+")
    for path in p.parse_args().trace:
        open_stream = gzip.open if path.name.endswith(".gz") else open
        with open_stream(path, "rt", encoding="utf-8-sig") as stream:
            print(path.name, "PASS nodes, paths, arcs", *check(json.load(stream)),flush=True)

if __name__ == "__main__":
    main()

