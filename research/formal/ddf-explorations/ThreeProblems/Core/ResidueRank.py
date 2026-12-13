"""Exact finite field rank tests for sparse bivariate moment recovery."""
from math import comb


def eliminate(matrix, prime):
    basis = {}
    for item in matrix:
        row = [int(a) % prime for a in item]
        for j in sorted(basis):
            c = row[j]
            if c:
                row = [(v-c*w) % prime for v, w in zip(row, basis[j])]
        pivot = next((i for i, v in enumerate(row) if v), None)
        if pivot is not None:
            scalar = pow(row[pivot], -1, prime)
            basis[pivot] = [v*scalar % prime for v in row]
    return len(basis)


def system(degree, order, moduli):
    cells = [(a, b) for a in range(degree+1) for b in range(degree-a+1)]
    rows = [[comb(a,i)*comb(b,j) for a,b in cells]
            for i in range(order) for j in range(order-i)]
    for p in moduli:
        rows.extend([int(x % p == i and y % p == j) for x,y in cells]
                    for i in range(p) for j in range(p))
    for c in range(degree+1):
        rows.extend([[int(fn(x,y) == c) for x,y in cells]
                     for fn in (lambda x,y:x, lambda x,y:y, lambda x,y:x+y)])
    return cells, rows


if __name__ == '__main__':
    for m in range(9,18):
        cells, matrix = system(m-1,9,(2,3,4,5,7))
        print(m, len(cells), eliminate(matrix,1009), flush=True)
