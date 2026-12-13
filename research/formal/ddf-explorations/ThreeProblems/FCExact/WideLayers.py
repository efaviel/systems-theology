"""Block deletion witnesses for the enlarged eight-point boundary."""
from functools import lru_cache
from pathlib import Path

from Hereditary import BLOCKS, deletions, emit, list_literal, load, placements, profile
from SmallCases import write_when_changed

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"


@lru_cache(maxsize=180000)
def spectrum(row):
    return sum(sum(32 ** ((a & b).bit_count()) for a in row) ** 2 for b in row)


def layers():
    seed = [r for r in load("n8.txt") if len(r) == 9]
    seed += [r for r in load("used8.txt") if len(r) == 9]
    return {9: seed, **{m: load(f"weak8-{m}.txt") for m in range(10, 15)}}


def write_data(data):
    lines = ["import FCExact.WeakData", "namespace ThreeProblems.FCExact.Weak",
             "def layer9 : Array (List Nat) := rows.toArray"]
    for m in range(10, 15):
        values = ",\n".join(list_literal(r) for r in data[m])
        lines.append(f"def layer{m} : Array (List Nat) := #[{values}]")
    lines.append("end ThreeProblems.FCExact.Weak")
    write_when_changed(ROOT / "WeakBoundData.lean", "\n\n".join(lines) + "\n")


def generate(k, parents, target):
    positive = (([r for r in load("used7.txt") if len(r) == 10]) if k == 10 else
                ([r for r in load("used8.txt") if len(r) == 12]) if k == 12 else [])
    targets = [*target, *positive]
    additions = [(r, g, tuple(sorted((*r, g)))) for r in parents for g in BLOCKS if g not in r]
    images = placements({h for _, _, h in additions}, targets)
    simple = {spectrum(r) for r in parents}
    refined = {profile(r)[1:] for r in parents}
    deep_keys, paired_keys = set(), set()
    for r, g, h in additions:
        if h in images:
            continue
        pieces = deletions(r, g)
        if any(spectrum(s) not in simple for s in pieces):
            continue
        if k != 10:
            raise ValueError("A later layer needs additional invariant refinement")
        old_deep = {p[:2] for p in refined}
        deep_cut = next((profile(s)[1] for s in pieces if profile(s)[1:3] not in old_deep), None)
        if deep_cut is not None:
            deep_keys.add(deep_cut)
        else:
            paired_keys.add(next(profile(s)[1] for s in pieces if profile(s)[1:] not in refined))
    def value(r):
        first = spectrum(r)
        if first in paired_keys:
            _, _, deep, pairs = profile(r)
            return pairs + (deep << 70)
        return profile(r)[2] if first in deep_keys else first
    allowed = {value(r) for r in parents}
    proof_rows = []
    for r in parents:
        bits, extra = 0, []
        for position, g in enumerate(BLOCKS):
            if g in r:
                continue
            h = tuple(sorted((*r, g)))
            if h in images:
                digit = 15
                extra.append(images[h])
            else:
                digit = next(index for index, s in enumerate(deletions(r, g)) if value(s) not in allowed)
            bits |= digit << (4 * position)
        proof_rows.append((bits, extra))
    print(k, len(parents), "parents,", len(images), "distinct kept placements,", len(deep_keys),
          "refined spectra and", len(paired_keys), "pair refinements", flush=True)
    return emit(k, parents, targets, proof_rows, allowed, deep_keys, paired_keys, widened=True)


if __name__ == "__main__":
    from PackLayers import pack
    data = layers()
    write_data(data)
    units = []
    for k in (14, 13, 12, 11, 10):
        units.extend(generate(k, data[k-1], data[k]))
    (WORK / "wide-modules.txt").write_text("\n".join(pack("wide",units)) + "\n", encoding="utf-8")
