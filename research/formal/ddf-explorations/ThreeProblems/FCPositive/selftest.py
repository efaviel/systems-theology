"""Cross-check the C++ proof engine on small cubes and malformed trees."""
from itertools import combinations
from pathlib import Path
import tempfile

from batch import WORK, run


def exhaustive(g, w):
    """Direct definition, with no appeal to a flow or to the search logic."""
    cube = range(1 << len(w))
    q = [sum(k if s >> i & 1 else -k for i, k in enumerate(w)) for s in cube]
    for mask in range(1 << len(cube)):
        b = {s for s in cube if mask >> s & 1}
        if sum(q[s] for s in b) >= 0:
            continue
        if all((s | t) in b for s in b for t in b.union(g)):
            return False
    return True


def main():
    WORK.mkdir(exist_ok=True)
    tested = 0
    with tempfile.TemporaryDirectory(dir=WORK) as folder:
        tree = Path(folder) / "small.tree"
        for sz in (1, 2, 3):
            for g in combinations(range(1, 8), sz):
                for w in [(1, 1, 1), (2, 0, 3)]:
                    want = exhaustive(g, w)
                    result = run(g, w, tree, 10000, 0)
                    if want:
                        if not result.startswith("PASS ") or not run(
                                g, w, tree, None, None, replay=True).startswith("PASS "):
                            raise ValueError((g, w, result))
                    elif not result.startswith("COUNTEREXAMPLE "):
                        raise ValueError((g, w, result))
                    tested += 1
        for bad in ("", "0", "1 0", "1 0 0 junk", "-1", "17"):
            tree.write_text(bad)
            if run((15,), (1, 1, 1, 1), tree, None, None, replay=True).startswith("PASS "):
                raise ValueError(f"accepted invalid proof {bad!r}")
        # A valid certificate must still reject appended data in replay.
        g, w = (1, 2, 4), (1, 1, 1)
        if not run(g, w, tree, 10000, 0).startswith("PASS "):
            raise ValueError("expected a valid certificate")
        tree.write_text(tree.read_text() + "0\n")
        if run(g, w, tree, None, None, replay=True).startswith("PASS "):
            raise ValueError("accepted trailing token")
    print(f"PASS {tested} direct comparisons, 7 malformed or invalid proofs rejected")


if __name__ == "__main__":
    main()

