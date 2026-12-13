"""Render seed witnesses and the complete finite search in the owned module directory."""
from collections import defaultdict
from pathlib import Path
from math import isqrt
from itertools import combinations

root = Path(__file__).resolve().parent
src = root / ".build" / "reduced.txt"

def save(path,text):
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text,encoding="utf-8")

def vec(a):
    return "#[" + ",".join(map(str,a)) + "]"

swaps = list(combinations(range(8), 2))
def fast_word(w):
    p = w >> 12
    p = [(p >> (4*i)) & 15 for i in range(8)]
    dest = [p.index(i) for i in range(8)]
    a = list(range(8))
    word = 0
    l = 0
    for j in range(8):
        if a[j] != dest[j]:
            lo,hi = sorted((a[j],dest[j]))
            code = 1+swaps.index((lo,hi))
            word |= code << (5*l); l+=1
            a = [lo if x==hi else hi if x==lo else x for x in a]
    assert a==dest and l<=7
    return (word<<12) | (w%4096)

def wordList(es):
    if len(es)<4:return "["+",".join(map(str,es))+"]"
    n=sum(e<<(54*j) for j,e in enumerate(es))
    assert all(e<1<<54 for e in es)
    return f"words {len(es)} 0x{n:x}"

def render(k, b, clauses, packed):
    # A fixed earlier subset excludes each certified next point in its cell.
    by = defaultdict(list)
    for u,w in clauses:
        w=fast_word(w)
        if not u:
            return f"""private theorem empty{b} : acceptsFast ((Seven.keep{k}[{b}]?).getD []) 0 {w} := by decide +kernel
theorem row{k}_{b} (b7 : Bad7) (b8 : Bad8) : RowCovered ((Seven.keep{k}[{b}]?).getD []) 0 :=
  empty_fast b7 b8 empty{b}

theorem evidence{k}_{b} : ∃ w : Nat, acceptsFast ((Seven.keep{k}[{b}]?).getD []) 0 w :=
  ⟨{w},empty{b}⟩
"""
        i = u.bit_length()-1
        by[u^(1<<i)].append((i,w))
    keys = sorted(by)
    sz=max(2,3*len(keys)+1)
    while any(sz%i==0 for i in range(2,isqrt(sz)+1)): sz+=1
    tab=[0]*sz; probe=1
    for j,u in enumerate(keys):
        h=u%sz
        t=1
        while tab[h]:
            h=(h+1)%sz;t+=1
        tab[h]=j+1;probe=max(probe,t)
    cells=[]
    for u in keys:
        es=sorted(by[u])
        mask=sum(1<<i for i,_ in es)
        ws=wordList([(w<<6)+i for i,w in es])
        cells.append((f"⟨{u},{mask},{ws}⟩",len(es)))
    cid=f"t{k}_{b}"
    # Chunk the kernel reductions, including the largest seven-point classes.
    parts=[[]]; complexity=0
    for c,size in cells:
        if complexity+size>280 and parts[-1]:
            parts.append([]);complexity=0
        parts[-1].append(c);complexity+=size
    out=[]
    base=f"((Seven.keep{k}[{b}]?).getD [])"
    p=f"0x{base_bits[k][b]:x}"
    f=f"(acceptsPacked {p})" if packed else f"(acceptsFast {base})"
    ck=f"(genericCheckCell {f})"
    if packed:
        out.append(f"private theorem base{k}_{b} : bits {base} = {p} := by decide +kernel")
    for j,part in enumerate(parts):
        pid=f"{cid}p{j}"
        out.extend([f"private def {pid} : Array Cell := {vec(part)}",
                    f"private theorem {pid}_ok : {pid}.toList.all {ck} := by decide +kernel"])
    r=" ++ ".join(f"{cid}p{j}" for j in range(len(parts)))
    ok=f"{cid}p0_ok"
    previous=f"{cid}p0"
    for j in range(1,len(parts)):
        pid=f"{cid}p{j}"
        ok=f"(@joinChecks {f} {previous} {pid} {ok} {pid}_ok)"
        previous=f"({previous} ++ {pid})"
    out.extend([f"private def {cid} : Table := ⟨{r},{vec(tab)},{probe}⟩",
      f"private theorem words{k}_{b} : {cid}.cells.toList.all {ck} := by",
      f"  exact {ok}",
      f"private theorem hit{k}_{b} : scan {cid} {9-k} 0 [0] := by decide +kernel",
      f"theorem row{k}_{b} (b7 : Bad7) (b8 : Bad8) : RowCovered {base} {9-k} :=",
      (f"  checked_packed {cid} base{k}_{b} b7 b8 words{k}_{b} hit{k}_{b}" if packed else f"  checked_fast {cid} b7 b8 words{k}_{b} hit{k}_{b}")])
    if k>=7:
        out.extend([f"theorem evidence{k}_{b} : ∃ t : Table,",
            f"    t.cells.toList.all (genericCheckCell (acceptsFast {base})) ∧ scan t {9-k} 0 [0] :=",
            f"  ⟨{cid},words{k}_{b},hit{k}_{b}⟩"])
    return "\n".join(out)+"\n"

def write(k,group,rows):
    m=rows[0][0];n=len(rows)
    packed = k==5 and group==1
    module="Packed" if packed else "Fast"
    text=f"import FCSeedEight.{module}\n\nnamespace ThreeProblems.FCSeedEight\nopen ThreeProblems.FCExact ThreeProblems.FCSeedEight.Fast\nset_option maxRecDepth 131072\nset_option maxHeartbeats 0\n\n"
    if k<9:
        text+="""private theorem joinChecks {f : Nat → Nat → Bool} {x y : Array Cell}
    (hx : x.toList.all (genericCheckCell f)) (hy : y.toList.all (genericCheckCell f)) :
    (x ++ y).toList.all (genericCheckCell f) := by
  rw [Array.toList_append,List.all_append,Bool.and_eq_true]
  exact ⟨hx,hy⟩

"""
    for b,cs in rows:text+=render(k,b,cs,packed)+"\n"
    text += "end ThreeProblems.FCSeedEight\n"
    save(root/f"Batch{k}_{group:02}.lean",text)

base_bits=defaultdict(list)
from Catalogues import read_tables
for k,rows in read_tables()[0].items():
    base_bits[k]=[sum(1<<a for a in row) for row in rows]
blocks=defaultdict(list)
with src.open() as f:
    for line in f:
        k,b,n=map(int,line.split())
        rows=[tuple(map(int,next(f).split())) for _ in range(n)]
        blocks[k].append((b,rows))
expected={5:126,6:111,7:16,8:3,9:1}
if {k:len(rows) for k,rows in blocks.items()} != expected:
    raise ValueError("The witness file does not contain all 257 seven-point bases")
for k,rows in blocks.items():
    if [b for b,_ in rows] != list(range(len(rows))):
        raise ValueError(f"Base indices at size {k} are not consecutive")
    for j in range(0,len(rows),4):
        write(k,j//4,rows[j:j+4])

def layer(k,rows):
    count=len(rows)
    out=[f"import FCSeedEight.Batch{k}_{j:02d}" for j in range((count+3)//4)]
    out+=["import FCSeedEight.Reduction","", "namespace ThreeProblems.FCSeedEight",
          "open ThreeProblems.FCExact","set_option maxRecDepth 65536","set_option maxHeartbeats 0","",
          f"theorem layer{k} (b7 : Bad7) (b8 : Bad8) : GoodLayer {k} Seven.keep{k} := by",
          f"  have checked : Seven.keep{k}.toList.all (fun r => r.all (fun a => decide (a<128))) := by decide +kernel",
          "  intro row hm","  constructor","  · intro a ha",
          "    exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp checked row (by simpa using hm)) a ha)",
          "  · obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm",
          f"    have hc : ∀ j : Nat, j < {count} → RowCovered ((Seven.keep{k}[j]?).getD []) {9-k} := by",
          "      intro j hj","      interval_cases j"]
    out.extend(f"      · exact row{k}_{b} b7 b8" for b,_ in rows)
    out.extend(["    simpa only [Array.getElem?_eq_getElem hi,Option.getD_some] using hc i hi",
                "", "end ThreeProblems.FCSeedEight", ""])
    save(root/f"Layer{k}.lean","\n".join(out))
for k in sorted(blocks):
    layer(k,blocks[k])

