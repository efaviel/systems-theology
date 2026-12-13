"""Independently replay the paired ten-point augmentation on the exported Lean data."""

from collections import Counter, defaultdict
from dataclasses import dataclass
from functools import cache
from itertools import combinations, permutations, product
from pathlib import Path
import re

HERE = Path(__file__).resolve().parent
POOL = [512 + t for t in range(512) if t.bit_count() == 3]
SWAPS = list(combinations(range(10), 2))
NUMBER = r"(?:0x[0-9a-f]+|[0-9]+)"


def integers(text):
    return tuple(int(s, 0) for s in re.findall(NUMBER, text))


def positions(bits):
    while bits:
        low = bits & -bits
        yield low.bit_length() - 1
        bits -= low


def bitmap(values):
    return sum(1 << x for x in set(values))


def permute(mask, labels):
    return sum(1 << labels[i] for i in positions(mask))


def pattern_db(tag):
    text = (HERE / f"{tag}Data.lean").read_text(encoding="utf-8")
    body = text.split("def db : Array Pattern := #[", 1)[1].split("\ndef ", 1)[0]
    rows = []
    for n, edges in re.findall(r"^  ⟨([789]),\[([0-9,]+)\]⟩", body, re.MULTILINE):
        row = integers(edges)
        assert all(x < 1 << int(n) and x.bit_count() == 4 for x in row)
        rows.append(row)
    codes = (HERE / f"Packed{tag}.lean").read_text(encoding="utf-8")
    saved = re.search(r"def codes : Array Nat := #\[([^\]]*)\]", codes)[1]
    assert tuple(bitmap(row) for row in rows) == integers(saved)
    return rows


@dataclass
class Root:
    name: str
    degree: int
    base: tuple
    allowed: int
    neighbors: tuple
    keys: tuple
    cut_ids: tuple
    singles: int
    pairs: tuple
    cut_words: tuple
    sides: tuple


def load_roots():
    roots = []
    for file in sorted(HERE.glob("PairRows[0-9].lean")):
        text = file.read_text(encoding="utf-8")
        for chunk in text.split("def root")[1:]:
            name = chunk.split(" ", 1)[0]
            head, words = chunk.split(f"def words{name} : Words := ⟨")
            base, allowed, edges = re.search(
                rf"Record := ⟨⟨\[([0-9,]+)\],({NUMBER}),#\[([^\]]*)\]", head
            ).groups()
            cuts = re.findall(rf"⟨({NUMBER}),\[([0-9,]*)\],0⟩", head)
            support, entries = words.split(f"def batch{name} : Batch :=")
            one, two, many = re.search(rf"({NUMBER}),#\[([^\]]*)\],\s*#\[([^\]]*)\]⟩", support).groups()
            sides = tuple((int(y), int(d), integers(s)) for y, d, s in
                          re.findall(r"⟨([0-8]),([67]),\[([0-9,]*)\],", entries))
            roots.append(Root(name, int(name[0]), integers(base), int(allowed, 0), integers(edges),
                              tuple(int(k, 0) for k, _ in cuts), tuple(integers(a) for _, a in cuts),
                              int(one, 0), integers(two), integers(many), sides))
    six = (HERE / "SixData.lean").read_text(encoding="utf-8")
    seven = (HERE / "SevenData.lean").read_text(encoding="utf-8").split("def bases :", 1)[1]
    expected = {(6, integers(s)) for s in re.findall(r"^def R\d+ : Record := ⟨⟨\[([0-9,]+)\],",
                                                       six, re.MULTILINE)}
    expected.update((7, integers(s)) for s in re.findall(r"^\[([0-9,]+)\]", seven, re.MULTILINE))
    assert len(roots) == len(expected) == 22
    assert {(r.degree, r.base) for r in roots} == expected
    return roots


@cache
def witness_map(word):
    labels = list(range(10))
    while word:
        digit = word & 63
        assert 1 <= digit <= len(SWAPS)
        a, b = SWAPS[digit - 1]
        labels = [b if x == a else a if x == b else x for x in labels]
        word >>= 6
    return tuple(labels)


def support(root, library, counts):
    base = frozenset(root.base)

    def witness(word, ids):
        row = library[word % 8192]
        labels = witness_map(word >> 13)
        allowed = base.union(POOL[i] for i in ids)
        assert all(permute(a, labels) in allowed for a in row), (root.name, word, ids)

    assert len(root.base) == len(base) == 20 - root.degree
    assert all(x < 512 and x.bit_count() == 4 for x in base)
    assert len(root.neighbors) == len(POOL) == len(root.pairs)
    assert len(root.keys) == len(root.cut_ids) == len(root.cut_words)
    mask = (1 << 72) - 1
    for i in range(len(POOL)):
        if not (root.allowed >> i) & 1:
            witness((root.singles >> (72 * i)) & mask, (i,))
            counts["singleton certificates"] += 1
        for j in range(i):
            edge = (root.neighbors[i] >> j) & 1
            assert edge == (root.neighbors[j] >> i) & 1
            if not edge and (root.allowed >> i) & (root.allowed >> j) & 1:
                witness((root.pairs[i] >> (72 * j)) & mask, (i, j))
                counts["pair certificates"] += 1
    for key, ids, word in zip(root.keys, root.cut_ids, root.cut_words, strict=True):
        assert bitmap(ids) == key
        witness(word, ids)
        counts["larger certificates"] += 1


def strip(mask, point):
    return (mask % (1 << point)) | ((mask >> (point + 1)) << point)


def insert_zero(mask, point):
    return (mask % (1 << point)) | ((mask >> point) << (point + 1))


def marked(root, point):
    core = tuple(sorted(strip(a, point) for a in root.base if not (a >> point) & 1))
    tail = tuple(sorted(strip(a, point) for a in root.base if (a >> point) & 1))
    return core, tail


@cache
def point_colors(core):
    return tuple(tuple(sorted(sum((a >> i) & (a >> j) & 1 for a in core)
                              for j in range(8))) for i in range(8))


@cache
def core_maps(source, target):
    src = defaultdict(list)
    dst = defaultdict(list)
    for i, (a, b) in enumerate(zip(point_colors(source), point_colors(target), strict=True)):
        src[a].append(i)
        dst[b].append(i)
    if {c: len(v) for c, v in src.items()} != {c: len(v) for c, v in dst.items()}:
        return ()
    target_set = set(target)
    result = []
    for parts in product(*(permutations(dst[c]) for c in src)):
        labels = list(range(8))
        for color, images in zip(src, parts, strict=True):
            for vertex, image in zip(src[color], images, strict=True):
                labels[vertex] = image
        if {permute(a, labels) for a in source} == target_set:
            result.append(tuple(labels))
    return tuple(result)


def all_sides(primary, roots):
    result = set()
    for y in range(9):
        target, primary_tail = marked(primary, y)
        for partner in roots:
            if primary.degree > partner.degree or len(primary_tail) > partner.degree:
                continue
            for b in range(9):
                source, tail = marked(partner, b)
                if primary.degree + len(primary_tail) != partner.degree + len(tail):
                    continue
                for labels in core_maps(source, target):
                    extra = tuple(sorted(512 + insert_zero(permute(a, labels), y) for a in tail))
                    result.add((y, partner.degree, extra))
    return result


def completions(root, counts):
    def extend(needed, avail, cuts):
        counts["completion states"] += 1
        if 0 in cuts or avail.bit_count() < needed:
            return
        if needed == 0:
            raise ValueError(f"unexcluded completion of {root.name}")
        while avail.bit_count() >= needed:
            bit = avail & -avail
            avail ^= bit
            ix = bit.bit_length() - 1
            children = avail & root.neighbors[ix]
            possible = bit | children
            extend(needed - 1, children, tuple(q & ~bit for q in cuts if not q & ~possible))

    for y, _, indexes in root.sides:
        assert len(indexes) == len(set(indexes)) <= root.degree
        assert all(not (POOL[i] >> y) & 1 for i in indexes)
        fixed = bitmap(indexes)
        if fixed & ~root.allowed or any((fixed & ~(1 << i)) & ~root.neighbors[i] for i in indexes):
            continue
        avail = root.allowed & bitmap(i for i, t in enumerate(POOL) if (t >> y) & 1)
        for i in indexes:
            avail &= root.neighbors[i]
        possible = fixed | avail
        extend(root.degree - len(indexes), avail, tuple(q & ~fixed for q in root.keys if not q & ~possible))


def main():
    roots = load_roots()
    libraries = {6: pattern_db("Six"), 7: pattern_db("Seven")}
    counts = Counter()
    for root in roots:
        support(root, libraries[root.degree], counts)
        exported = {(y, d, tuple(POOL[i] for i in ids)) for y, d, ids in root.sides}
        assert len(exported) == len(root.sides) and exported == all_sides(root, roots), root.name
        counts["complete marked sides"] += len(exported)
        completions(root, counts)
    assert counts["complete marked sides"] == 3337
    print(dict(counts))


if __name__ == "__main__":
    main()
