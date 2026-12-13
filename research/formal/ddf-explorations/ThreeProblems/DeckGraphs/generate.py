"""Build the exact row and column strip bijections used by Tables.lean."""

from collections import defaultdict
from itertools import permutations
from pathlib import Path
import sys

from verify import CASES, NINE, bits, transpose


def strips(masks, k, lower):
    # The first rank is sampled, the other is retained whole.
    width = 10 if k == 9 else k
    rows, b = (masks, width) if lower else (transpose(masks, width), 6)
    cap = 4 if k == 9 else (3 if lower else k - 4)
    result = defaultdict(dict)
    for mask in range(1 << len(rows)):
        if mask.bit_count() > cap:
            continue
        best = None
        for p in permutations(bits(mask)):
            cols = transpose(tuple(rows[i] for i in p), b)
            order = tuple(sorted(range(b), key=cols.__getitem__))
            key = tuple(cols[j] for j in order)
            candidate = (key, p, order)
            if best is None or candidate < best:
                best = candidate
        key, p, q = best
        result[len(p), key][mask] = p, q
    return result


def permutations_for(k, left, right, lower):
    x, y = (strips(m, k, lower) for m in (left, right))
    assert x.keys() == y.keys()
    n = 18 if k == 9 else 8+k
    sel, other = (2, 8) if lower else (8, 2)
    d = 6 if lower else n-8
    table = [tuple(range(n))] * (1 << d)
    reverse = list(range(1 << d))
    for key in x:
        u, v = x[key], y[key]
        # Fix every subset that already has the same induced strip type.
        same = sorted(u.keys() & v.keys())
        src = same + sorted(u.keys() - v.keys())
        dst = same + sorted(v.keys() - u.keys())
        for i, j in zip(src, dst, strict=True):
            p, q = u[i]
            r, s = v[j]
            z = list(range(n))
            for a, b in zip(p, r, strict=True):
                z[sel+a] = sel+b
            for a, b in zip(sorted(set(r)-set(p)), sorted(set(p)-set(r)), strict=True):
                z[sel+a] = sel+b
            for a, b in zip(q, s, strict=True):
                z[other+a] = other+b
            assert sorted(z) == list(range(n))
            table[i] = tuple(z)
            reverse[j] = i
    assert sorted(reverse) == list(range(1 << d))
    print(f"k={k} lower={lower} distinct perms={len(set(table))}, "
          f"moved subsets={sum(i != j for i, j in enumerate(reverse))}")
    return table, reverse


def packed(seq, width):
    assert all(0 <= code < (1 << width) for code in seq)
    return sum(code << (width * i) for i, code in enumerate(seq))


def lean_table(k, left, right, lower):
    table, reverse = permutations_for(k, left, right, lower)
    n = 18 if k == 9 else 8+k
    d = 6 if lower else n-8
    offset = 2 if lower else 8
    name = ("L" if lower else "U") + str(k)
    # Dictionary compression lets the kernel check each distinct permutation
    # once. A 16-bit number selects a permutation (or its source subset).
    uniq = sorted(set(table))
    forward = packed([packed(p, 5) for p in uniq], 96)
    backward = packed([packed([p.index(i) for i in range(n)], 5) for p in uniq], 96)
    select = packed([uniq.index(p) for p in table], 16)
    back = packed(reverse, 16)
    return f"""
private def forward{name} : ℕ := 0x{forward:x}
private def backward{name} : ℕ := 0x{backward:x}
private def select{name} : ℕ := 0x{select:x}
private def back{name} : ℕ := 0x{back:x}

private theorem valid{name} : ValidTable {n} {len(uniq)} forward{name} backward{name} := by
  unfold ValidTable
  decide +kernel

def φ{name} (S : Finset (Fin {n})) : Equiv.Perm (Fin {n}) :=
  lookupPerm forward{name} backward{name} valid{name}
    (Fin.ofNat {len(uniq)} (getSlot select{name} (subsetCode {offset} S)))

def ψ{name} (S : Finset (Fin {n})) : Finset (Fin {n}) :=
  ({name}).filter fun x => (getSlot back{name} (subsetCode {offset} S)).testBit (x.val - {offset})
"""


HEADER = """import DeckGraphs.Certificates

/-!
# Generated strip matchings for the 15, 16 and 18 event witnesses

Regenerate with generate.py. The kernel verifies that every selected table
entry is an actual permutation. The incidence and coverage checks are separate.
The packed tables use five bits per event, sixteen bits per subset index and
one 96-bit word per permutation. Entries are in increasing index order from
the least significant end.
-/

namespace DeckGraphs

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def L7 : Finset (Fin 15) := {2,3,4,5,6,7}
def U7 : Finset (Fin 15) := {8,9,10,11,12,13,14}
def L8 : Finset (Fin 16) := {2,3,4,5,6,7}
def U8 : Finset (Fin 16) := {8,9,10,11,12,13,14,15}
def L9 : Finset (Fin 18) := {2,3,4,5,6,7}
def U9 : Finset (Fin 18) := {8,9,10,11,12,13,14,15,16,17}

private def subsetCode {n : ℕ} (offset : ℕ) (S : Finset (Fin n)) : ℕ :=
  ∑ x ∈ S, 2 ^ (x.val - offset)

private def getSlot (table i : ℕ) := (table >>> (16 * i)) % 65536

private def atWord {n : ℕ} [NeZero n] (table i : ℕ) (x : Fin n) : Fin n :=
  Fin.ofNat n ((table >>> (96 * i + 5 * x.val)) % 32)

private def ValidTable (n m : ℕ) [NeZero n] (f g : ℕ) : Prop :=
  ∀ i : Fin m, ∀ x : Fin n,
    atWord g i.val (atWord f i.val x) = x ∧ atWord f i.val (atWord g i.val x) = x

private def lookupPerm {n m : ℕ} [NeZero n] (f g : ℕ)
    (valid : ValidTable n m f g) (i : Fin m) : Equiv.Perm (Fin n) where
  toFun := atWord f i.val
  invFun := atWord g i.val
  left_inv x := (valid i x).1
  right_inv x := (valid i x).2
"""


if __name__ == "__main__":
    parts = [HEADER]
    for k, left, right in CASES[:2] + [NINE]:
        if k == 7:
            right = (108, 86, 113, 50, 25, 14)
        elif k == 9:
            right = (960, 804, 664, 330, 166, 43)
        for lower in (True, False):
            parts.append(lean_table(k, left, right, lower))
    parts.append("\nend DeckGraphs\n")
    output = Path(__file__).with_name("Tables.lean")
    result = "".join(parts)
    if "--check" in sys.argv:
        if output.read_text(encoding="utf-8") != result:
            raise ValueError("Tables.lean differs from the regenerated certificates")
        print("PASS generated Lean tables")
    else:
        output.write_text(result, encoding="utf-8")
