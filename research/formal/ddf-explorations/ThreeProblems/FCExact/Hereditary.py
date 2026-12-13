"""Produce one-block deletion certificates for the three upper eight-point layers."""
from functools import lru_cache
from itertools import permutations
from pathlib import Path

ROOT = Path(__file__).resolve().parent
WORK = ROOT / ".build"
BLOCKS = [b for b in range(256) if b.bit_count() == 4]


def load(name):
    with (WORK / name).open() as file:
        return sorted(tuple(map(int, line.split()[1:])) for line in file)


@lru_cache(maxsize=100000)
def profile(row):
    degrees = [sum((a >> i) & 1 for a in row) for i in range(8)]
    traces = [sum(32 ** (a & b).bit_count() for a in row) for b in row]
    first = sum(t * t for t in traces)
    deep = sum(sum(32 ** (a & b).bit_count() * t for a, t in zip(row, traces)) ** 2 for b in row)
    pair = sum(32 ** sum(((a >> i) & 1) * ((a >> j) & 1) for a in row)
               for i in range(8) for j in range(8))
    return sum(32 ** d for d in degrees), first, deep, pair


def deletions(row, additional):
    return [tuple(sorted((additional, *row[:index], *row[index + 1:]))) for index in range(len(row))]


def placements(candidates, targets):
    # Each numerical permutation is independently checked in Lean.
    hits = {}
    for labels in permutations(range(8)):
        bits = [1 << i for i in labels]
        image = {a: sum(bits[i] for i in range(8) if (a >> i) & 1) for a in BLOCKS}
        inverse = sum(i << (4 * j) for i, j in enumerate(labels))
        for index, row in enumerate(targets):
            mapped = tuple(sorted(image[a] for a in row))
            if mapped in candidates and mapped not in hits:
                hits[mapped] = 256 + (inverse << 16) + index
    return hits


def list_literal(values):
    return "[" + ",".join(map(str, values)) + "]"


def emit(k, parents, targets, witnesses, code, deep_keys, pair_keys, widened=False):
    prefix = f"WideHer{k}" if widened else f"EightHer{k}"
    ns = f"ThreeProblems.FCExact.Weak.L{k}" if widened else f"ThreeProblems.FCExact.Hereditary.L{k}"
    table = (lambda size: f"Weak.layer{size}") if widened else (lambda size: f"Eight.keep{size}")
    before, after = table(k - 1), table(k)
    open_names = "open ThreeProblems.FCExact ThreeProblems.FCNineCover ThreeProblems.FCExact.Catalogue"
    header = ["import FCExact.EightHereditary", "import FCExact.Consequences"]
    if widened:
        header.extend(["import FCExact.WideFast", "import FCExact.WeakBoundData"])
    positive = (("_root_.FCBulk.Checked0344", "FCBulk.SevenRows00") if k == 10 else
                ("_root_.FCBulk.Checked1283", "FCBulk.EightLargest") if k == 12 else None)
    if positive:
        header.append(f"import {positive[1]}")
    header += [f"namespace {ns}", open_names, "set_option maxRecDepth 131072", "set_option maxHeartbeats 0"]
    if widened and k == 10:
        inv = f"quickRefine {list_literal(sorted(deep_keys))} {list_literal(sorted(pair_keys))}"
    elif widened:
        inv = "quickSpectrum"
    elif k == 10:
        inv = f"refine {list_literal(sorted(deep_keys))} {list_literal(sorted(pair_keys))}"
    elif k == 11:
        inv = "intersections"
    else:
        inv = "degreeInvariant 8"
    core = header + [
        f"def inv : Invariant 8 := {inv}",
        "def codes : Array Nat := #" + list_literal(sorted(code)),
        f"def target : Array (List Nat) := {after}" +
        (f" ++ #[{positive[0]}.generators]" if positive else ""),
        f"theorem facts : ∀ A ∈ {before}.toList, Good 8 A ∧ tableAllows codes (inv.value A) = true :=\n"
        "  facts_of_check (by decide +kernel)",
        f"end {ns}",
    ]
    (ROOT / f"{prefix}Data.lean").write_text("\n\n".join(core) + "\n", encoding="utf-8")
    names, units = [], [f"{prefix}Data"]
    chunk = 8 if widened else 4
    for start in range(0, len(parents), chunk):
        unit = f"{prefix}_{start // chunk:02}"
        lines = [f"import FCExact.{prefix}Data", f"namespace {ns}", open_names,
                 "set_option maxRecDepth 131072", "set_option maxHeartbeats 0"]
        for index in range(start, min(len(parents), start + chunk)):
            bits, more = witnesses[index]
            nm = f"part{index}"
            lines += [f"theorem {nm} : Checked 8 inv.value (tableAllows codes) target Eight.blocks "
                      f"({before}.toList.drop {index} |>.take 1) :=\n"
                      f"  checked_of_layer (ws:=[({bits},{list_literal(more)})]) (by decide +kernel)"]
            names.append(nm)
        lines.append(f"end {ns}")
        (ROOT / f"{unit}.lean").write_text("\n\n".join(lines) + "\n", encoding="utf-8")
        units.append(unit)
    def join(xs):
        if len(xs) == 1:
            return xs[0]
        mid = len(xs) // 2
        return f"({join(xs[:mid])}.join {join(xs[mid:])})"
    lines = [*(f"import FCExact.{name}" for name in units[1:]), f"namespace {ns}", open_names,
             "set_option maxRecDepth 131072", "set_option maxHeartbeats 0",
             f"private theorem checked : Checked 8 inv.value (tableAllows codes) target Eight.blocks "
             f"{before}.toList := {join(names)}",
             f"theorem next (base : Covers 8 {k-1} {before}.toList) : Covers 8 {k} {after}.toList := by"]
    if widened:
        lines.insert(-2, "open ThreeProblems.FCExact.Hereditary")
    if positive:
        lines[-1] += f"\n  have wide := advance inv _ base facts complete_blocks checked\n" \
                    f"  apply drop_positive (r:={positive[0]}.generators) _ (by simpa [target] using wide)"
        if k == 12:
            lines[-1] += f"\n  exact {positive[0]}.positive"
        else:
            lines[-1] += f"\n  apply lift_positive _ {positive[0]}.positive\n  decide +kernel"
    else:
        lines[-1] += "\n  exact advance inv _ base facts complete_blocks checked"
    lines += ["#print axioms next", f"end {ns}"]
    (ROOT / f"{prefix}.lean").write_text("\n\n".join(lines) + "\n", encoding="utf-8")
    return [*units, prefix]


def generate(k):
    all_rows = load("n8.txt")
    parents = [r for r in all_rows if len(r) == k - 1]
    targets = [r for r in all_rows if len(r) == k]
    if k in (10, 12):
        positive_file = "used7.txt" if k == 10 else "used8.txt"
        targets += [r for r in load(positive_file) if len(r) == k]
    additions = [(r, g, tuple(sorted((*r, g)))) for r in parents for g in BLOCKS if g not in r]
    matches = placements({h for _, _, h in additions}, targets)
    deep_keys, pair_keys = set(), set()
    original = [profile(r) for r in parents]
    if k == 10:
        for row, g, full in additions:
            if full in matches:
                continue
            deleted = [profile(s) for s in deletions(row, g)]
            if any(y[1] not in {x[1] for x in original} for y in deleted):
                continue
            distinguished = next((y[1] for y in deleted if y[1:3] not in {x[1:3] for x in original}), None)
            if distinguished is not None:
                deep_keys.add(distinguished)
            else:
                pair_keys.add(next(y[1] for y in deleted if y[1:] not in {x[1:] for x in original}))
    def value(x):
        degree, inter, deep, pairs = x
        if k == 12:
            return degree
        if inter in pair_keys:
            return pairs + (deep << 70)
        return deep if inter in deep_keys else inter
    allowed = {value(x) for x in original}
    witnesses = []
    for row in parents:
        digits, more = 0, []
        for pos, g in enumerate(BLOCKS):
            if g in row:
                continue
            ext = tuple(sorted((*row, g)))
            if ext in matches:
                digit = 15
                more.append(matches[ext])
            else:
                digit = next(i for i, sub in enumerate(deletions(row, g)) if value(profile(sub)) not in allowed)
            digits |= digit << (4 * pos)
        witnesses.append((digits, more))
    print(k, len(parents), "parents,", len(matches), "distinct target presentations,",
          len(deep_keys), "deep keys,", len(pair_keys), "pair keys", flush=True)
    return emit(k, parents, targets, witnesses, allowed, deep_keys, pair_keys)


if __name__ == "__main__":
    from PackLayers import pack
    units = []
    for k in (12, 11, 10):
        units.extend(generate(k))
    (WORK / "hereditary-modules.txt").write_text("\n".join(pack("hereditary",units)) + "\n", encoding="utf-8")
