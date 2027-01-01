"""Seven paired-tip allocations. Python 3.10+, no third-party libraries."""

from itertools import combinations


def check(name, prices, mass, center, demands):
    """Verify an allocation on a chosen sublink, using actual mass numerators."""
    entries = mass.split()
    links = [set(e) for e in entries[::2]]
    amounts = list(map(int, entries[1::2]))
    support = sorted(set().union(*links))
    assert len(links) == len(amounts) and center not in support
    assert sum(amounts) == prices[center] - demands
    assert all(k > 0 for k in amounts)
    tested = 0
    for size in range(len(support) + 1):
        for s in combinations(support, size):
            S = set(s)
            if any(link < S for link in links):
                continue
            charge = sum(m * ((1 << len(link & S)) - 1) for m, link in zip(amounts, links))
            value = sum(prices[i] for i in S)
            assert charge <= value, (name, center, s, charge, value)
            tested += 1
    return tested


def test():
    total = cases = 0

    def row(name, price, data, inside_main, tail_b=False):
        nonlocal total, cases
        assert set(price) == set(data)
        assert all(0 < w <= 95 for w in price.values())
        assert min(price[i] for i in inside_main) >= 40
        assert sum(price[i] for i in inside_main) >= 140
        count = sum(check(name, price, links, center, 40 if tail_b and center == 'b' else 0)
                    for center, links in data.items())
        # Supply an outside point by one old arm and three tail links.
        count += check(name, dict(price, j=60), inside_main+' 20', 'j', 40)
        print(name, count)
        total += count
        cases += 1

    # b lies in the old tail. Choose two old points carrying new arms.
    common = dict(x=45, a=45, b=90)
    base = dict(x='ab 45', a='xb 45', b='xa 30 uvy 20')
    row('tail, y and t', dict(common, u=60,v=60,y=60,t=60),
        dict(base, u='vy 30 vt 30', v='uy 30 ut 30',
             y='uv 40 xab 20', t='uv 40 xab 20'), 'uvy', True)
    row('tail, u and v', dict(common, u=60,v=60,y=40,t=40),
        dict(base, u='vy 20 vt 20 xab 20', v='uy 20 ut 20 xab 20',
             y='uv 40', t='uv 40'), 'uvy', True)
    row('tail, v and t', dict(common, u=54,v=66,y=40,t=60),
        dict(base, u='vy 24 vt 30', v='uy 18 ut 24 xab 24',
             y='uv 40', t='uv 40 xab 20'), 'uvy', True)

    # b is one old anchor.
    row('anchor', dict(common, v=72,y=54,t=54),
        dict(x='ab 45', a='xb 45', b='xa 30 vy 30 vt 30',
             v='by 36 bt 36', y='bv 54', t='bv 54'), 'bvy')

    # b is one old tip.
    row('tip, u', dict(common, u=95,v=85,t=60),
        dict(x='ab 45', a='xb 45', b='xa 30 uv 60', t='uv 60',
             u='vb 40 vt 35 xab 20', v='ub 50 ut 35'), 'uvt')

    # Only t carries a new arm. In both cases the two unnamed
    # positions of E have price 60, whether core or tail labels.
    def last(which, prices, data):
        nonlocal total, cases
        full = dict(prices, u=60,v=60,t=60)
        data = dict(data, u='vb 30 vt 30', v='ub 30 ut 30', t='uv 40 xab 20')
        full['p'] = full['q'] = 60
        assert max(full.values()) <= 95
        count = sum(check(which, full, links, center, 0) for center, links in data.items())
        count += check(which, dict(full,j=60), 'uvt 20', 'j', 40)
        print(which, count)
        total += count
        cases += 1

    last('tip, t, xa', dict(x=60,a=60,b=80),
         dict(x='ab 40 apq 20', a='xb 40 xpq 20', b='xa 40 uv 40'))
    last('tip, t, xb', dict(x=50,a=40,b=70),
         dict(x='ab 30 bpq 20', a='xb 40', b='xa 30 uv 40'))
    # Remaining mass 40 over three distinct tail triples at unit prices 60.
    assert 40 <= 60 and 3*40 <= 2*60 and 13*40 <= 3*3*60
    print('Total', cases, 'allocations,', total, 'admissible subsets')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    test()
