"""Emit the finite masks for all transpositions on nine points."""

from itertools import combinations
from pathlib import Path

from Generate import HERE


def swap_data(n, i, j):
    d = (1 << j) - (1 << i)
    up = sum(1 << b for b in range(1 << n) if b >> i & 1 and not b >> j & 1)
    down = up << d
    fixed = ((1 << (1 << n)) - 1) ^ (up | down)
    image = [j if b == i else i if b == j else b for b in range(n)]
    p = sum(b << (4*k) for k,b in enumerate(image))
    return f"⟨{d},{hex(up)},{hex(down)},{hex(fixed)},{hex(p)}⟩"


def write_moves(path):
    s = """import FCNineCover.Moves

/-! # The thirty-six transpositions on the nine-point universe -/

namespace ThreeProblems.FCNineCover.Moves

open ThreeProblems.FCSeedEight.Fast (Swap)

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536
"""
    rows = [swap_data(9, i, j) for i,j in combinations(range(9), 2)]
    groups = [rows[i:i+4] for i in range(0,len(rows),4)]
    for j, g in enumerate(groups):
        s += f"\nprivate def group{j} : Array Swap := #["+",\n  ".join(g)+"]\n"
        s += f"private theorem valid{j} : group{j}.toList.all (swapValid 9) := by decide +kernel\n"
    s += """
private theorem both {x y : Array Swap} (h : x.toList.all (swapValid 9))
    (k : y.toList.all (swapValid 9)) : (x++y).toList.all (swapValid 9) := by
  rw [Array.toList_append,List.all_append,Bool.and_eq_true]
  exact ⟨h,k⟩
"""
    def join(xs, fn):
        if len(xs)==1: return xs[0]
        m=len(xs)//2
        return fn(join(xs[:m],fn),join(xs[m:],fn))
    table=join([f"group{i}" for i in range(len(groups))],lambda a,b:f"({a}++{b})")
    proof=join([f"valid{i}" for i in range(len(groups))],lambda a,b:f"(both {a} {b})")
    s+=f"\ndef nineMoves : Array Swap := {table}\n"
    s+=f"\nprivate theorem allMoves : nineMoves.toList.all (swapValid 9) := {proof}\n"
    s+="""
theorem nineMoves_valid : ∀ t∈nineMoves, swapValid 9 t := by
  intro t ht
  exact List.all_eq_true.mp allMoves t (by simpa using ht)

end ThreeProblems.FCNineCover.Moves
"""
    path.write_text(s,encoding="utf-8",newline="\n")


if __name__ == "__main__":
    write_moves(HERE / "NineMoves.lean")
