"""Reproduce the seeded layer tests with Python 3.10+ and a native C++20 compiler."""
from itertools import combinations
from pathlib import Path
from random import Random
from subprocess import run
import os


def require(test, message):
    if not test:
        raise AssertionError(message)


def initialization(seed):
    r = Random(seed)
    rotations = [r.randrange(4) for _ in range(5)]
    return r, rotations, r.choice([5, 6, 7]), r.choice([1, 2])


def score(n):
    return (n*n - 3*n + (4, 6, 6, 8)[n % 4]) // 4


def strict(blocks, bases, weights):
    n = len(bases)
    margin = [0] * n
    for i, basis in enumerate(bases):
        test = {s for s in range(1 << n)
                if not s & (1 << i) or any(s & q == q for q in basis)}
        for s in test:
            require(all(s | r in test for r in test), "union")
            require(all(s | g in test for g in blocks), "stability")
        for j in range(n):
            margin[j] += weights[i] * sum(1 if s >> j & 1 else -1 for s in test)
    require(max(margin) < 0, margin)
    return margin


def draft_a(research, temporary):
    r, rotations, m, n_reverse = initialization(6197483050508995155)
    require((rotations, m, n_reverse) == ([2, 3, 1, 1, 3], 5, 2), "seed A")
    reverse = r.sample(range(8), 2)
    require(reverse == [6, 7], "first reverse links")
    forward = [c | (1 << y) for c in (7, 11) for y in range(4, 8)]
    blocks = [15, 240, *forward]
    # Independent relabeling inside each layer sends its rotated labels to 0123.
    rev = [(112, 176)[i // 4] | (1 << (i % 4)) for i in reverse]
    keep = (0, 1, 2, 3, 4, 5, 7)
    induced = [sum(1 << i for i, x in enumerate(keep) if g >> x & 1)
               for g in blocks + rev if g & 64 == 0]
    require(set(induced) == {15, 23, 39, 71, 27, 43, 75, 116, 120}, "seven-point deletion")
    exe = temporary / "seeded-weight.exe"
    run(["clang++", "-std=c++20", "-O3", "-march=native",
         str(research / "FCDual" / "RootVerifier.cpp"), "-o", str(exe)], check=True)
    path = temporary / "seeded-a.txt"
    path.write_text(" ".join(map(str, [7, *([1]*7), len(induced), *induced])), encoding="ascii")
    result = run([str(exe), str(path), "12000", "1"], capture_output=True, text=True, check=True)
    print("Original A", result.stdout.strip())
    b = blocks + [rev[0]]
    bases = [(7, 11), (7, 11), (7, 180), (11,), (240, 23, 27, 180),
             (240, 39, 43, 180), (240, 71, 75), (240, 135, 139, 180)]
    margin = strict(b, bases, [65, 65, 29, 24, 8, 8, 2, 8])
    print("Single-reverse A", margin)


def draft_b():
    r, rotations, width, omissions = initialization(6382006777135136977)
    require((rotations, width, omissions) == ([1, 1, 0, 0, 3], 6, 1), "seed B")
    missing = [[r.randrange(6) for _ in range(4)] for _ in range(2)]
    require(missing == [[1, 2, 2, 0], [4, 0, 3, 1]], "first two pairs")
    common = [sorted(set(range(6)) - set(a)) for a in missing]
    require(common == [[3, 4, 5], [2, 5]], "common targets")
    print("B complete product on first layer and common later targets", common)
    # A smaller complete product has a separator, so it cannot exclude B.
    graph = [3 | (1 << (2+i)) | (1 << (5+j)) for i in range(3) for j in range(3)]
    bases = [[g for g in graph if g >> i & 1] for i in range(8)]
    print("B three-by-three subproduct", strict(graph, bases, [6, 6, 1, 1, 1, 1, 1, 1]))


def draft_c():
    r, rotations, width, errors = initialization(1990659699015515945)
    threshold = r.choice([11, 12, 13, 14])
    require((rotations, width, errors, threshold) == ([1, 2, 1, 0, 2], 6, 2, 13), "seed C")
    cuts = [r.randrange(1, 7) for _ in range(24)]
    print("C first widths", cuts)
    tail = [sum(1 << i for i in a) for a in combinations(range(9), 4)][:15]
    blocks = set(tail)
    m, k = 9, 4
    lifted = {g << k for g in blocks} | {15}
    lifted |= {c | (1 << (4+i)) for c in (7, 11) for i in range(m)}
    exceptional = 3 | (1 << 4) | (1 << 5)
    require(len(blocks) == score(m) and exceptional not in lifted, "width-four counterexample")
    lifted.add(exceptional)
    require(len(lifted) == 35 and score(13) == 34, "size")
    print("C width-four counterexample", len(lifted), score(13))
    for total in range(13, 1025):
        for k, a, q in ((1,0,0), (2,0,0), (3,1,0), (4,2,1), (5,2,5), (6,3,2)):
            n = total-k
            room = score(total) - score(n) - a*n - q
            require(room >= (0 if k == 4 else 2), (total, k, room))
    print("C all six local increments verified through order 1024")


if __name__ == "__main__":
    folder = Path(__file__).resolve().parent
    build = folder / ".build"
    build.mkdir(exist_ok=True)
    os.environ["TMP"] = str(build)
    os.environ["TEMP"] = str(build)
    draft_a(folder.parent, build)
    draft_b()
    draft_c()
