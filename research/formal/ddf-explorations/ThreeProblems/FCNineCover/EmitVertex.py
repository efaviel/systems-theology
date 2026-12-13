"""Emit a checked marked-vertex row with its minimal integer certificates.

Input is the sparse output of VertexCertificates.cpp. Pattern and permutation
identifiers are remapped to the actual small tables used by each instance.
"""

from collections import defaultdict
from math import isqrt
from pathlib import Path
import sys

from Generate import HERE, SOURCE, read, list_nat


def candidates(path, index):
    rows = iter(path.read_text().splitlines())
    for header in rows:
        k, j, count = map(int, header.split())
        rules = [tuple(map(int, next(rows).split())) for _ in range(count)]
        if index == j:
            return k, j, rules
    raise ValueError(f"record {index} absent from {path}")


def positive_sources():
    sources = []
    for name in ("used7.txt", "used8.txt"):
        sources.append([list(map(int,line.split()[1:])) for line in (SOURCE/name).read_text().splitlines()])
    weights = (SOURCE.parent/"Weights8.txt").read_text().splitlines()
    sources.append([list(map(int,line.split()[2:10])) for line in weights])
    return sources


def emit(path, index, output):
    k, j, rules = candidates(path, index)
    if not all(u for u, _ in rules):
        raise ValueError("an empty clause needs only its immediate positive witness")
    rows = (SOURCE / ("o8_8.txt" if k==8 else "n8.txt")).read_text().splitlines()
    bases = sorted(tuple(map(int,s.split()[1:])) for s in rows if int(s.split()[0]) == k)
    source = positive_sources()
    categories = sorted({(w%4, (w>>2)%16384) for _,w in rules})
    positive = [(c,i) for c,i in categories if c!=3]
    survivors = [i for c,i in categories if c==3]
    indexPos = {r:i for i,r in enumerate(positive)}
    indexKeep = {r:i for i,r in enumerate(survivors)}
    if survivors:
        raise ValueError("this compact example expects a base with no retained extension")
    by = defaultdict(list)
    for u, w in rules:
        c, i, p = w%4, (w>>2)%16384, w>>16
        # The shared sieve reads the low six bits as the new triple index.
        tag = 2*indexPos[c,i] + p*131072
        z = u.bit_length()-1
        by[u^(1<<z)].append((z, tag))
    cell = []
    keys = sorted(by)
    prime = max(2,3*len(keys)+1)
    while any(prime % i==0 for i in range(2,isqrt(prime)+1)):
        prime += 1
    slots = [0]*prime
    bound = 1
    for j0, pre in enumerate(keys):
        # Linear-probe lookups check the actual preceding mask before accepting.
        pos, depth = pre%prime, 1
        while slots[pos]:
            pos = (pos+1)%prime
            depth += 1
        slots[pos] = j0+1
        bound = max(bound,depth)
        items = sorted(by[pre])
        exclusion = sum(1<<z for z,_ in items)
        words = [(tag<<6)+z for z,tag in items]
        cell.append((f"⟨{pre},{exclusion},{list_nat(words)}⟩", len(words)))
    parts, weight = [[]],0
    for c,w in cell:
        if parts[-1] and weight+w > 60:
            parts.append([])
            weight=0
        parts[-1].append(c)
        weight+=w
    s='''import FCNineCover.Sources

/-! # A five-triple thirteen-block seed with an empty surviving row -/

namespace ThreeProblems.FCNineCover.SeedExample

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact ThreeProblems.FCSeedEight
open ThreeProblems.FCNineCover

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

'''
    s+="def base : List Nat := "+list_nat(bases[j])+"\n"
    s+="private def pos : Array (List Nat) := #["+",\n  ".join(list_nat(source[c][i]) for c,i in positive)+"]\n"
    s+="private def origins : List Nat := "+list_nat([4*i+c for c,i in positive])+"\n"
    s+="private theorem cert_sources : allSources pos.toList origins := by decide +kernel\n"
    s+="private def accepted := clause triples base pos #[]\n"
    for z,entries in enumerate(parts):
        s+=f"\nprivate def cells{z} : Array Cell := #["+",\n  ".join(entries)+"]\n"
        s+=f"private theorem words{z} : cells{z}.toList.all (genericCheckCell accepted) := by decide +kernel\n"
    ids=[f"cells{x}" for x in range(len(parts))]
    s+='\nprivate theorem joined {x y : Array Cell} (h₁ : x.toList.all (genericCheckCell accepted))\n    (h₂ : y.toList.all (genericCheckCell accepted)) :\n    (x++y).toList.all (genericCheckCell accepted) := by\n  rw [Array.toList_append,List.all_append,Bool.and_eq_true]\n  exact ⟨h₁,h₂⟩\n'
    def balanced(names, f):
        if len(names)==1:return names[0]
        h=len(names)//2
        return f(balanced(names[:h],f),balanced(names[h:],f))
    comb=balanced(ids, lambda l,r:f"({l}++{r})")
    proof=balanced([f"words{x}" for x in range(len(parts))],lambda l,r:f"(joined {l} {r})")
    s+=f"\nprivate def table : Table := ⟨{comb},#{list_nat(slots)},{bound}⟩\n"
    s+=f"private theorem cert_words : table.cells.toList.all (genericCheckCell accepted) :=\n  {proof}\n"
    s+=f"private theorem checked : scanN triples.size table {13-k} 0 [0] := by decide +kernel\n"
    s+=f'''
theorem eliminated (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r)) :
    Augment13 base {13-k} [] := by
  apply row_by_scan base pos #[] table (by decide +kernel) triples_complete _ cert_words checked
  intro r hr
  obtain ⟨w,hw⟩ := allSources_at cert_sources (by simpa using hr : r ∈ pos.toList)
  exact source_sound red7 red8 supp hw

end ThreeProblems.FCNineCover.SeedExample
'''
    output.write_text(s,encoding='utf-8',newline='\n')
    print(f"Emitted base {j} with {len(rules)} clauses and {len(positive)} positive patterns")


if __name__ == "__main__":
    emit(Path(sys.argv[1]),int(sys.argv[2]),Path(sys.argv[3]))
