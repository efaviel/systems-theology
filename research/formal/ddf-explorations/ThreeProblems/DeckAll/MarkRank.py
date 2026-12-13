"""A sufficient condition on one fixed bipartite base from Nine.tex."""

from collections import Counter
from itertools import permutations, product
from math import comb
from random import Random
import argparse

PRIME = 65521


def tree_shapes(size_limit):
    # Each shape is a multiset of indices of already-built child shapes.
    shapes, sizes = [()], [1]
    for size in range(2,size_limit+1):
        available = len(shapes)
        def extend(low, weight, indices):
            if weight == 0:
                yield tuple(indices)
                return
            for i in range(low,available):
                if sizes[i] > weight:
                    return
                indices.append(i)
                yield from extend(i,weight-sizes[i],indices)
                indices.pop()
        new = list(extend(0,size-1,[]))
        shapes.extend(new)
        sizes.extend([size]*len(new))
    return shapes


SHAPES = tree_shapes(7)


def signature_rows(rows, other_size):
    groups = sorted(set(rows))
    degree = [r.bit_count() for r in rows]
    cols = [sum(1 << i for i,r in enumerate(rows) if r & (1 << j))
            for j in range(other_size)]
    representatives = [rows.index(r) for r in groups]
    for d in sorted(set(degree)):
        yield [int(degree[i] == d) for i in representatives]
    # Cached sums over neighbors of each rooted tree.
    lower, upper = [[r.bit_count() for r in rows]], [[c.bit_count() for c in cols]]
    for children in SHAPES[1:]:
        values = [1]*len(rows)
        upper_values = [1]*other_size
        for child in children:
            values=[a*b % PRIME for a,b in zip(values,lower[child])]
            upper_values=[a*b % PRIME for a,b in zip(upper_values,upper[child])]
        yield [values[i] for i in representatives]
        lower.append([sum(upper_values[j] for j in range(other_size) if r & (1 << j))%PRIME
                      for r in rows])
        upper.append([sum(values[i] for i in range(len(rows)) if c & (1 << i))%PRIME
                      for c in cols])
    # Two same-side roots, b distinct common neighbors, and additional leaves.
    for b in range(2,6):
        for a in range(6-b):
            for c in range(6-b-a):
                yield [degree[i]**c * sum(degree[j]**a*comb((rows[i]&rows[j]).bit_count(),b)
                       for j in range(len(rows)) if j != i) % PRIME for i in representatives]


def side_basis(rows, other_size):
    n=len(set(rows))
    pivots={}
    for vector in signature_rows(rows,other_size):
        for i in range(n):
            if not vector[i]:
                continue
            if i not in pivots:
                inverse=pow(vector[i],-1,PRIME)
                pivots[i]=[v*inverse % PRIME for v in vector]
                break
            multiple=vector[i]
            vector=[(x-multiple*y)%PRIME for x,y in zip(vector,pivots[i])]
        if len(pivots)==n:
            break
    return list(pivots.values())


def excluded(rows, other_size):
    cols=[sum(1 << i for i,r in enumerate(rows) if r & (1 << j)) for j in range(other_size)]
    return (len(side_basis(rows,other_size))==len(set(rows))
            and len(side_basis(cols,len(rows)))==len(set(cols)))


def subset_signatures(values, basis):
    groups = sorted(set(values))
    weights = [tuple(row[groups.index(v)] for row in basis) for v in values]
    result = [(0,)*len(basis)]
    for w in weights:
        result += [tuple((x+y) % PRIME for x,y in zip(old,w)) for old in result]
    return result


def symmetry_actions(rows, cols):
    column_types = sorted(set(cols))
    types = {col:i for i,col in enumerate(column_types)}
    row_degrees = [r.bit_count() for r in rows]
    classes = [[i for i,d in enumerate(row_degrees) if d==value]
               for value in sorted(set(row_degrees))]
    column_counts = Counter(cols)
    actions = []
    for permuted in product(*(permutations(c) for c in classes)):
        permutation = [0]*len(rows)
        for cls, image in zip(classes,permuted):
            for i,j in zip(cls,image):
                permutation[i] = j
        images = [0]
        for j in permutation:
            images += [mask | (1 << j) for mask in images]
        if any(column_counts[col] != column_counts[images[col]] for col in column_types):
            continue
        type_image = tuple(types[images[col]] for col in column_types)
        actions.append((images,type_image))
    return actions


def column_selections(cols):
    types = sorted(set(cols))
    counts = [(0,)*len(types)]
    for col in cols:
        i = types.index(col)
        counts += [old[:i]+(old[i]+1,)+old[i+1:] for old in counts]
    return counts


def mark_orbit(a,b_counts,actions):
    images = []
    for row_image,type_image in actions:
        b_image = [0]*len(b_counts)
        for i,j in enumerate(type_image):
            b_image[j] = b_counts[i]
        images.append((row_image[a],tuple(b_image)))
    return min(images)


def fixed_base_test(rows, other_size, compare_cards=False, exact=False):
    from CheckNine import decorated_key, card_profiles
    cols = [sum(1 << i for i,r in enumerate(rows) if r & (1 << j))
            for j in range(other_size)]
    left_basis = side_basis(rows,other_size)
    right_basis = side_basis(cols,len(rows))
    if len(left_basis)==len(set(rows)) and len(right_basis)==len(set(cols)):
        return 1
    a_sig = subset_signatures(rows,left_basis)
    b_sig = subset_signatures(cols,right_basis)
    actions = symmetry_actions(rows,cols)
    b_counts = column_selections(cols)
    buckets = {}
    for a in range(1,1 << len(rows)):
        allowed = (1 << other_size)-1
        for i,r in enumerate(rows):
            if a & (1 << i):
                allowed &= r
        b = allowed
        while b:
            key = a_sig[a],b_sig[b]
            orbit = mark_orbit(a,b_counts[b],actions)
            buckets.setdefault(key,{})[orbit] = (a,b)
            b = (b-1) & allowed
    undecided = [list(group.values()) for group in buckets.values() if len(group)>1]
    if not undecided:
        return 2
    # Compare one host per distinct marking orbit. Skipping a stage may only
    # leave more bases undecided.
    n = len(rows)+other_size+1
    def host(a,b):
        return tuple((r << len(rows)) | ((1 << (n-1)) if a & (1 << i) else 0)
                     for i,r in enumerate(rows))+(0,)*other_size+(b << len(rows),)
    tied = []
    for group in undecided:
        keys = {}
        for a,b in group:
            order = host(a,b)
            keys.setdefault(decorated_key(order),[]).append(order)
        tied.extend(v for v in keys.values() if len(v)>1)
    if not tied:
        return 3
    if n>=9 and compare_cards:
        unresolved = []
        for group in tied:
            histograms = [card_profiles(order,9) for order in group]
            for i,h in enumerate(histograms):
                unresolved.extend((group[i],group[j]) for j,other in enumerate(histograms[:i]) if other==h)
        if not unresolved:
            return 4
        if exact:
            from SecondTrial import deck, invariants
            for p,q in unresolved:
                if invariants(p)==invariants(q) and deck(p,9)==deck(q,9):
                    print("Distinct directed marking orbits with equal data:",p,q)
                    return 0
            return 5
    return 0


def active(rows, n):
    union=0
    for r in rows:
        if r==0:
            return False
        union |= r
    return union==(1 << n)-1


def check_orbits():
    from SecondTrial import canon
    bases = marks = 0
    for code in range(1 << 9):
        rows = tuple((code >> (3*i)) & 7 for i in range(3))
        if not active(rows,3):
            continue
        cols = [sum(1 << i for i,r in enumerate(rows) if r & (1 << j)) for j in range(3)]
        actions = symmetry_actions(rows,cols)
        selections = column_selections(cols)
        from_orbit,from_order = {},{}
        for a in range(1,8):
            for b in range(1,8):
                if any(a & (1 << i) and b & ~r for i,r in enumerate(rows)):
                    continue
                key = mark_orbit(a,selections[b],actions)
                order = tuple((r << 3) | (64 if a & (1 << i) else 0)
                              for i,r in enumerate(rows))+(0,0,0,b << 3)
                full = canon(order)
                assert from_orbit.setdefault(key,full)==full
                assert from_order.setdefault(full,key)==key
                marks += 1
        bases += 1
    print(f"PASS marking orbits against full isomorphism on {bases} labelled bases and {marks} insertions")


def run():
    assert len(SHAPES)==85
    check_orbits()
    count=passed=0
    for code in range(1 << 12):
        rows=tuple((code >> (4*i)) & 15 for i in range(3))
        if active(rows,4):
            count+=1
            passed+=excluded(rows,4)
    print(f"All labelled active 3-by-4 bases: {passed}/{count} excluded")
    rng=Random(17411)
    for l,u in ((6,7),(6,8),(7,7),(5,8),(5,9)):
        n=0
        stages=Counter()
        while n<512:
            rows=tuple(rng.randrange(1 << u) for _ in range(l))
            if active(rows,u):
                n+=1
                stages[fixed_base_test(rows,u,compare_cards=True)]+=1
        print(f"Seeded active {l}-by-{u} sample, first passing stage counts:",sorted(stages.items()))


if __name__=='__main__':
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument('--rows',type=int,nargs='+',help='active lower-neighbourhood row masks')
    parser.add_argument('--columns',type=int,help='size of the upper rank')
    args=parser.parse_args()
    if args.rows is None and args.columns is None:
        run()
    elif (args.rows and args.columns and len(args.rows)+args.columns in (13,14)
          and all(0<r<1 << args.columns for r in args.rows) and active(args.rows,args.columns)):
        print("First passing stage",fixed_base_test(args.rows,args.columns,compare_cards=True,exact=True))
    else:
        parser.error('supply active row masks and a column count with total size 13 or 14')
