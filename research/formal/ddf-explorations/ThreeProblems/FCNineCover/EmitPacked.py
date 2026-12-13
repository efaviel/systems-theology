"""Emit a marked-vertex proof using simultaneous swaps of a packed family."""

from collections import defaultdict
from itertools import combinations
from math import isqrt
from pathlib import Path
import sys

from Emit import balance
from EmitVertex import candidates, positive_sources
from Generate import HERE, SOURCE, list_nat, read


def moved_word(p):
    image = [(p >> (4*i)) % 16 for i in range(9)]
    assert sorted(image) == list(range(9))
    pairs = list(combinations(range(9),2))
    moves = []
    for i in range(9):
        j = image[i]
        if i != j:
            pair = tuple(sorted((i,j)))
            moves.append(pairs.index(pair)+1)
            image = [j if a==i else i if a==j else a for a in image]
    assert image == list(range(9))
    return sum(move << (6*k) for k,move in enumerate(moves))


def table_parts(rules):
    by = defaultdict(list)
    for u, w in rules:
        assert u
        last = u.bit_length()-1
        by[u ^ (1 << last)].append((last,w))
    size = 3*len(by)+1
    while any(size % i==0 for i in range(2,isqrt(size)+1)):
        size+=1
    slots = [0]*size
    cells, limit = [], 1
    for j, key in enumerate(sorted(by)):
        p, probes = key%size, 1
        while slots[p]:
            p, probes = (p+1)%size, probes+1
        slots[p] = j+1
        limit = max(limit,probes)
        words = sorted(by[key])
        mask = sum(1<<b for b,_ in words)
        data = list_nat([(w<<6)+b for b,w in words])
        cells.append((len(words),f"⟨{key},{mask},{data}⟩"))
    groups, weight = [[]],0
    for n, cell in cells:
        if groups[-1] and weight+n>128:
            groups.append([])
            weight=0
        groups[-1].append(cell)
        weight+=n
    return groups,slots,limit


def emit(path, j, dest):
    k, j, rules = candidates(path,j)
    rows = (SOURCE/("o8_8.txt" if k==8 else "n8.txt")).read_text().splitlines()
    base = sorted(tuple(map(int,s.split()[1:])) for s in rows if int(s.split()[0])==k)[j]
    patterns = [*positive_sources(),read(13)]
    subjects = sorted({(w%4,(w>>2)%16384) for _,w in rules})
    lookup = {key:i for i,key in enumerate(subjects)}
    packed = []
    for c,i in subjects:
        row = patterns[c][i]
        assert len(row)==len(set(row))
        packed.append(sum(1<<a for a in row))
    pool = [256+t for t in range(256) if t.bit_count()==3]
    rewritten = []
    for u,r in rules:
        c,i,p = r%4,(r>>2)%16384,r>>16
        source = set(base) | {a for z,a in enumerate(pool) if u>>z&1}
        row = patterns[c][i]
        def pull(a):
            return sum((a >> ((p >> (4*z))%16)&1) << z for z in range(9))
        target = set(map(pull,row))
        assert target <= source
        word = moved_word(p)
        moved = row
        swaps = list(combinations(range(9),2))
        for t in range(8):
            v=(word>>(6*t))%64
            if not v: break
            x,y=swaps[v-1]
            def swap(b):
                return b ^ ((1<<x)|(1<<y)) if (b>>x ^ b>>y)&1 else b
            moved=list(map(swap,moved))
        assert set(moved)==target
        rewritten.append((u,(word<<16)+lookup[c,i]))
    if not all(u for u,_ in rewritten):
        raise ValueError("Use positive_old_row for a positive base")
    groups,slots,limit=table_parts(rewritten)
    ns=f"Base{k}Row{j}"
    s=f"""import FCNineCover.MoveSources
import FCNineCover.NineMoves

/-! # A checked size-{k} base extended by {13-k} marked triples -/

namespace ThreeProblems.FCNineCover.{ns}

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact ThreeProblems.FCSeedEight
open ThreeProblems.FCNineCover ThreeProblems.FCNineCover.Moves
open ThreeProblems.FCSeedEight.Fast (bits)

set_option maxHeartbeats 5000000
set_option maxRecDepth 65536

def base : List Nat := {list_nat(base)}
private def patterns : Array Nat := #["""
    s+=",\n  ".join(hex(i) for i in packed)+"]\n"
    s+="private def origins : List Nat := "+list_nat([c+4*i for c,i in subjects])+"\n"
    s+="private theorem sources : verifiedSubjects patterns.toList origins := by decide +kernel\n"
    s+=f"private def accepted := Moves.accepts nineMoves patterns triples (bits base) {13-k} 8\n"
    for i,group in enumerate(groups):
        s+=f"\nprivate def cells{i} : Array Cell := #["+ ",\n  ".join(group)+"]\n"
        s+=f"private theorem words{i} : cells{i}.toList.all (genericCheckCell accepted) := by decide +kernel\n"
    names = [f"cells{i}" for i in range(len(groups))]
    table = balance(names,lambda a,b:f"({a}++{b})")
    proof = balance([f"words{i}" for i in range(len(groups))],lambda a,b:f"(joined {a} {b})")
    s+="""
private theorem joined {x y : Array Cell} (l : x.toList.all (genericCheckCell accepted))
    (r : y.toList.all (genericCheckCell accepted)) : (x++y).toList.all (genericCheckCell accepted) := by
  rw [Array.toList_append,List.all_append,Bool.and_eq_true]
  exact ⟨l,r⟩
"""
    s+=f"\nprivate def table : Table := ⟨{table},#{list_nat(slots)},{limit}⟩\n"
    s+=f"private theorem all_words : table.cells.toList.all (genericCheckCell accepted) := {proof}\n"
    s+=f"private theorem scan_done : scanN triples.size table {13-k} 0 [0] :=\n  (scanStrict_eq ..).symm.trans (by decide +kernel)\n"
    s+=f"""
theorem checked (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r)) :
    Augment13 base {13-k} keep13.toList := by
  apply row_by_moves nineMoves base patterns triples keep13.toList {13-k} 8 table nineMoves_valid
    (by decide +kernel) _ triples_complete all_words scan_done
  intro p hp
  exact verifiedSubjects_sound red7 red8 supp sources p (by simpa using hp)

end ThreeProblems.FCNineCover.{ns}
"""
    dest.write_text(s,encoding="utf-8",newline="\n")
    print(f"base={k}/{j} witnesses={len(rules)} distinct_patterns={len(packed)}",flush=True)


if __name__=="__main__":
    emit(Path(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]))
