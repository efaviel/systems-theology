"""Cross-check a high-coverage pattern by a separate FC verifier and explicit maps."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
sys.path[:0]=[str(ROOT/"FCDual"),str(ROOT/"FCSearch"/".build")]
from embed9 import contained


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("record",type=Path)
    p.add_argument("destination",type=Path)
    p.add_argument("--paths", type=Path)
    args=p.parse_args()
    row=json.loads(args.record.read_text())
    idx=int(args.record.stem)
    g,w=row["family"],row["weights"]
    size=len(g)
    label=f"{size}_{idx:05d}"
    inp=" ".join(map(str,[9,*w,len(g),*g]))
    data=WORK/("independent-"+label+".txt")
    data.write_text(inp+"\n",encoding="ascii")
    if args.paths:
        sys.path.insert(0,str(ROOT/"FCPositive"))
        from TraceReplay import check
        trace=json.loads(args.paths.read_bytes())
        assert trace["family"]==g and trace["weights"]==w and trace["n"]==9
        nodes,paths,arcs=check(trace)
        confirmation=f"Verified {nodes} decision nodes, {paths} integral augmentations and {arcs} residual arc references"
    else:
        z=subprocess.run([ROOT/"FCDual"/".build"/"root.exe",data,"1000000","1"],text=True,capture_output=True,check=True)
        assert z.stdout.startswith("PASS")
        confirmation=z.stdout.strip()
    cov=(WORK/f"coverage{size}.txt").read_text().splitlines()[idx-1]
    count,*ids=map(int,cov.split())
    targets=[ids[:count],ids[count+1:]]
    assert len(targets[1])==ids[count]
    allmaps=[]
    for path,indices in zip(("o9_14.txt","o9newA.txt"),targets):
        lines=(ROOT/"FCExact"/".build"/path).read_text().splitlines()
        maps=[]
        for i in indices:
            target=list(map(int,lines[i-1].split()[1:]))
            perm=contained(g,target)
            assert perm is not None and sorted(perm)==list(range(9))
            def remap(m):
                return sum(1<<perm[j] for j in range(9) if m>>j&1)
            assert all(remap(a) in target for a in g)
            maps.append([i,perm])
        allmaps.append(maps)
    obj=dict(family=g,weights=w,tree=list(map(int,args.record.with_suffix(".tree").read_text().split())),
             verifier=confirmation,anchors14=allmaps[0],anchors13=allmaps[1])
    args.destination.write_text(json.dumps(obj,separators=(",",":")),encoding="ascii")
    print(idx,confirmation,"maps",len(allmaps[0]),len(allmaps[1]),flush=True)


if __name__=="__main__":
    main()


