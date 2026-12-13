"""Reference implementation of the packed generator transfers used by the Lean checker."""

import argparse
from pathlib import Path
from random import Random

from FastMetadata import column


WIDTH = 40
MAX_LANE = (1 << WIDTH) - 1


def scatter(n, generator, word):
    if not 0 <= generator < 1 << n or word < 0:
        raise ValueError("invalid packed transfer")
    for j in range(n):
        if generator >> j & 1:
            high = word & (MAX_LANE * column(WIDTH, n, j))
            word = high + ((word - high) << (WIDTH * (1 << j)))
    return word


def stack(words, width):
    return sum(word << (width * q) for q, word in enumerate(words))


def scatter_matrix(n, generators, words):
    if len(generators) != len(words):
        raise ValueError("one generator is required for each packed row")
    size = 1 << n
    row_width = WIDTH * size
    if any(not 0 <= g < size for g in generators):
        raise ValueError("generator outside the ground set")
    if any(word < 0 or word.bit_length() > row_width for word in words):
        raise ValueError("oversize or negative packed row")
    matrix = stack(words, row_width)
    full = MAX_LANE * column(WIDTH, n, None)
    for j in range(n):
        low = full - MAX_LANE * column(WIDTH, n, j)
        mask = stack((low if g >> j & 1 else 0 for g in generators), row_width)
        move = matrix & mask
        matrix = matrix - move + (move << (WIDTH * (1 << j)))
    return matrix


def expected(amounts, generator):
    return sum(x << (WIDTH * (a | generator)) for a, x in enumerate(amounts))


def check():
    rng = Random(330704658)
    cases = matrices = 0
    for n in range(1, 11):
        size = 1 << n
        amounts = [rng.randrange(1 << 16) for _ in range(size)]
        word = stack(amounts, WIDTH)
        for g in {0, size - 1, *(rng.randrange(size) for _ in range(30))}:
            assert scatter(n, g, word) == expected(amounts, g)
            cases += 1
    for n in range(11):
        size = 1 << n
        for rows in [0, 1, 2, 5, 9]:
            generators = [rng.randrange(size) for _ in range(rows)]
            words, targets = [], []
            for g in generators:
                amounts = [rng.randrange(1 << 16) for _ in range(size)]
                words.append(stack(amounts, WIDTH))
                targets.append(expected(amounts, g))
            assert scatter_matrix(n, generators, words) == stack(targets, WIDTH * size)
            matrices += 1
    print("checked", cases, "individual transfers and", matrices, "transfer matrices by exact expansion")


def check_record(path):
    import sys
    sys.dont_write_bytecode = True
    sys.path.insert(0, str(Path(__file__).resolve().parent.parent / "FCBulk"))
    from Factor import factor, read_subject

    cert = read_subject(path)
    n = cert["n"]
    size = 1 << n
    roots = sorted(set(cert["family"]))
    tree, _ = factor(cert)
    moves = groups = root_moves = root_groups = matrices = 0
    pending = [tree]
    while pending:
        node = pending.pop()
        if node.token:
            pending.extend((node.left, node.right))
        sources, destinations = {}, {}
        for word in node.moves:
            amount, kind = divmod(word // (size * size), 2)
            if kind:
                continue
            a = word % size
            g = (word // size) % size
            sources[g] = sources.get(g, 0) + (amount << (WIDTH * a))
            destinations[g] = destinations.get(g, 0) + (amount << (WIDTH * (a | g)))
            moves += 1
            root_moves += g in roots
        for g, value in sources.items():
            assert scatter(n, g, value) == destinations[g]
        groups += len(sources)
        root_count = sum(g in sources for g in roots)
        if root_count:
            rows = [sources.get(g, 0) for g in roots]
            target = stack((destinations.get(g, 0) for g in roots), WIDTH * size)
            assert scatter_matrix(n, roots, rows) == target
            root_groups += root_count
            matrices += 1
    print(f"{path.name}: {moves} moves in {groups} groups. "
          f"Root generators cover {root_moves} moves in {root_groups} groups and {matrices} matrices.")


if __name__ == "__main__":
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--record", action="append", default=[], type=Path,
                        help="also replay a raw or integer-packed certificate record, optionally gzip-compressed")
    for_record = parser.parse_args().record
    check()
    for path in for_record:
        check_record(path)

