"""Check several independent numerical parts in one Lean invocation."""
from pathlib import Path
import re
from SmallCases import write_when_changed

ROOT=Path(__file__).resolve().parent


def combine(prefix, start, chunk_size, title, join_name, inventory):
    names=sorted(p.stem for p in ROOT.glob(prefix+"*.lean")
                 if re.fullmatch(re.escape(prefix)+r"\d+",p.stem))
    names=[n for n in names if int(n[len(prefix):])>=start]
    joins=(ROOT/(join_name+".lean")).read_text(encoding="utf-8")
    for at in range(0,len(names),chunk_size):
        group=names[at:at+chunk_size]
        bundle=f"{title}{at//chunk_size:02d}"
        marker="import FCExact."+bundle
        sources=[(ROOT/(n+".lean")).read_text(encoding="utf-8") for n in group]
        imports=dict.fromkeys(line for source in sources for line in source.splitlines()
                              if line.startswith("import "))
        bodies=["\n".join(line for line in source.splitlines() if not line.startswith("import ")).strip()
                for source in sources]
        write_when_changed(ROOT/(bundle+".lean"),"\n".join(imports)+"\n\n"+"\n\n".join(bodies)+"\n")
        for pos,n in enumerate(group):
            joins=joins.replace("import FCExact."+n+"\n",marker+"\n" if pos==0 else "")
            if n in inventory:
                i=inventory.index(n)
                inventory[i:i+1]=[bundle] if pos==0 else []
    write_when_changed(ROOT/(join_name+".lean"),joins)


def pack(mode,units):
    if mode=="hereditary":
        combine("EightHer10_",6,4,"EightHer10Pack","EightHer10",units)
    if mode=="capped":
        combine("CapPacket4_",12,4,"Cap4Pack","CapGroup4",units)
        combine("CapPacket5_",1,4,"Cap5Pack","CapGroup5",units)
    if mode=="wide":
        combine("WideHer10_",0,6,"WideHer10Pack","WideHer10",units)
        combine("WideHer11_",0,4,"WideHer11Pack","WideHer11",units)
    return units


if __name__=="__main__":
    import argparse
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("mode",choices=["hereditary","capped","wide"])
    args=parser.parse_args()
    files={"hereditary":"hereditary-modules.txt","capped":"cap3-modules.txt","wide":"wide-modules.txt"}
    inventory=ROOT/".build"/files[args.mode]
    units=pack(args.mode,inventory.read_text().splitlines())
    inventory.write_text("\n".join(units)+"\n",encoding="utf8")

