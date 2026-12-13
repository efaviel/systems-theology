"""Rebuild the paired deletion table from the two permanent nine-point catalogues."""
from ast import literal_eval
from itertools import permutations, product
from pathlib import Path
import json
import re

HERE=Path(__file__).resolve().parent
FCS=HERE.parent/"FCSearch"
IDS={6:[22,56,187,215],
     7:[593,918,1204,1226,1283,1284,1844,2297,2299,2563,2978,3118,3265,3311,3389,3799,3802,3803]}

def ls(a):return "["+",".join(map(hex,a))+"]"

def strip(s,y):return (s%(1<<y))|((s>>(y+1))<<y)

def expand(s,y):return 512+(s%(1<<y))+((s>>y)<<(y+1))

def word(xs):return sum(1<<a for a in set(xs))

def fields(core):
    m=[[sum(bool((s>>i)&(s>>j)&1) for s in core) for j in range(8)] for i in range(8)]
    return [m[i][i]+32*sum(16**(16*m[j][j]+m[j][i]) for j in range(8)) for i in range(8)]

def catalogues():
    s=(FCS/"SixData.lean").read_text(encoding="utf-8-sig")
    six=[]
    for i in IDS[6]:
        m=re.search(rf"def R{i} : Record := ⟨⟨(\[[^\]]+\])",s)
        if not m:raise ValueError(f"missing degree-six base {i}")
        six.append(literal_eval(m.group(1)))
    s=(FCS/"SevenData.lean").read_text(encoding="utf-8-sig")
    m=re.search(r"def bases : List \(List Nat\) := (\[.*?\]\s*\])",s,re.S)
    if not m:raise ValueError("missing degree-seven bases")
    seven=literal_eval(m.group(1))
    if len(seven)!=len(IDS[7]):raise ValueError("degree-seven base count")
    return {6:six,7:seven}

def main():
    roots=[]
    for d,bases in catalogues().items():
        for id,A in zip(IDS[d],bases,strict=True):
            for y in range(9):
                C=tuple(sorted(strip(s,y) for s in A if not s>>y&1))
                T=tuple(sorted(strip(s,y) for s in A if s>>y&1))
                tags=fields(C)
                roots.append((d,id,A,y,len(T),C,T,tags,sum(x*x for x in tags)))
    assert len(roots)==198
    all_options=[];flattened=[]
    count=matches=0
    for d,id,A,y,c,C,T,left,stamp in roots:
        found=set()
        for dy,_,B,b,z,D,U,right,stamp2 in roots:
            if d>dy or c>dy or d+c!=dy+z or stamp!=stamp2:continue
            parts=[([i for i,t in enumerate(right) if t==v],[j for j,t in enumerate(left) if t==v]) for v in set(right)]
            if any(len(s)!=len(t) for s,t in parts):continue
            for perms in product(*(permutations(t) for _,t in parts)):
                p=[0]*8
                for (src,_),dst in zip(parts,perms):
                    for a,e in zip(src,dst):p[a]=e
                count+=1
                def image(m):return sum(1<<p[i] for i in range(8) if m>>i&1)
                if {image(m) for m in D}==set(C):
                    matches+=1
                    found.add((dy,tuple(sorted(image(m) for m in U))))
        options=sorted(found)
        all_options.append(options)
        flattened.extend([d,id,y,dy,[expand(a,y) for a in xs]] for dy,xs in options)
    assert len(flattened)==3337
    independent=FCS/".build"/"pairanchor_sides.json"
    if independent.is_file():
        assert json.loads(independent.read_bytes())==flattened,"completion certificate ordering differs"
    text=["import FCPositive.PairTypes\nimport Mathlib.Data.List.FinRange\n\nnamespace FCPositive.Paired\n"]
    for i,(r,options) in enumerate(zip(roots,all_options,strict=True)):
        d,_,A,y,c,C,T,tags,stamp=r
        ops=",\n    ".join(f"⟨{dy},{word(bs):#x},{ls(bs)}⟩" for dy,bs in options)
        text.append(f"def mark{i:03d} : Mark :=\n  ⟨{d},{ls(A)},{y},{c},{ls(C)},{ls(T)},\n   #{ls(tags)},{stamp:#x},[\n    {ops}]⟩\n")
    text.append("def roots : Array Mark := #["+",".join(f"mark{i:03d}" for i in range(198))+"]\n")
    text.append("def root (i : Fin 198) : Mark := roots[i.val]?.getD mark000\n\nend FCPositive.Paired\n\nnamespace FCPositive\n\nopen Paired\n\ndef pairSides : List PairSide := (List.finRange 198).flatMap fun i =>\n  (root i).options.map (side (root i))\n\nend FCPositive\n")
    code="\n".join(text)
    destination=HERE/"PairData.lean"
    if not destination.is_file() or destination.read_text(encoding="utf-8")!=code:
        destination.write_text(code,encoding="utf-8")
    print("198 marked rows, 3337 distinct normalized sides,",count,"color-compatible bijections,",matches,"exact core maps",flush=True)

if __name__=="__main__":
    main()
