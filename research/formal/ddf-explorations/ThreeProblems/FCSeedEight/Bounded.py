"""Emit minimum-degree nine-block certificates through the shared eight-point checker."""
from collections import defaultdict
from pathlib import Path
import re
import sys

root=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(root.parent/"FCExact"))
from SmallCases import render_batched

def write(path, text):
    if not path.exists() or path.read_text(encoding="utf-8") != text:
        path.write_text(text,encoding="utf-8")

def convert(word):
    if word%4 == 3:
        return 4*((word >> 32)-1)+3
    return ((word >> 12) << 16) | (word % 4096)

def row_text(k,b,entries):
    text=render_batched(9,k,b,entries).replace("Eight.codes9", "codes9")
    pat=r"(private theorem exhaust[0-9]+_[0-9]+ : scan ([a-z0-9_]+) ([0-9]+) 0 \[0\] :=) by decide \+kernel"
    text=re.sub(pat,r"\1 (scanStrict_eq 35 \2 \3 0 [0]).symm.trans (by decide +kernel)",text)
    base=f"((Seven.keep{k}[{b}]?).getD [])"
    return text+f"""

theorem evidence{k}_{b} : ∃ (t : Table) (p : Array (SmallPackets.Checked 9 codes9 {base})),
    t.cells.toList.all (genericCheckCell (SmallPackets.accepts 9 {9-k} codes9 {base} p)) ∧
      scan t {9-k} 0 [0] := ⟨t{k}_{b},p{k}_{b},checks{k}_{b},exhaust{k}_{b}⟩
"""

def write_layer(k,records,pilot):
    groups=[]
    group=[]
    load=0
    for b,entries in records:
        if group and (load+len(entries)>1250 or len(group)>=6):
            groups.append(group)
            group=[]
            load=0
        group.append((b,entries))
        load += len(entries)
    if group: groups.append(group)
    modules=[]
    for j,rows in enumerate(groups):
        if pilot and j!=0: break
        name=f"Marked{k}_{j:03}"
        top=["import FCExact.BulkSmall","import FCSeedEight.DegreeSeed","",
            "namespace ThreeProblems.FCSeedEight.Bounded",
            "open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage",
            "set_option maxRecDepth 131072","set_option maxHeartbeats 0",
            *(row_text(k,b,es) for b,es in rows),"end ThreeProblems.FCSeedEight.Bounded",""]
        write(root/f"{name}.lean","\n\n".join(top))
        modules.append(name)
    if pilot:return
    lines=[*(f"import FCSeedEight.{m}" for m in modules),"",
        "namespace ThreeProblems.FCSeedEight.Bounded",
        "open ThreeProblems.FCExact ThreeProblems.FCExact.SmallCoverage",
        "set_option maxRecDepth 131072","set_option maxHeartbeats 0"]
    items=",\n".join(f"    ⟨((Seven.keep{k}[{b}]?).getD []),row{k}_{b}⟩" for b,_ in records)
    lines += [f"private def results : List (BaseResult 9 {9-k} codes9) := [\n{items}]",
        f"theorem marked{k} (b7 : Bad7) (b8 : Bad8) : Good 9 {k} codes9 Seven.keep{k} :=",
        f"  complete_layer Seven.keep{k} results (by decide +kernel) (by decide +kernel) b7 b8",
        "end ThreeProblems.FCSeedEight.Bounded",""]
    write(root/f"Marked{k}.lean","\n".join(lines))

def main():
    layers=defaultdict(list)
    with (root/".build"/"degree-reduced.txt").open() as f:
        for line in f:
            k,b,n=map(int,line.split())
            rows=[]
            for _ in range(n):
                u,w=map(int,next(f).split())
                rows.append((u,convert(w)))
            layers[k].append((b,rows))
    pilot="--pilot" in sys.argv
    for k in ([5] if pilot else [5,6]):
        records=layers[k]
        assert [b for b,_ in records]==list(range({5:126,6:111}[k]))
        write_layer(k,records,pilot)
if __name__=="__main__":
    main()
