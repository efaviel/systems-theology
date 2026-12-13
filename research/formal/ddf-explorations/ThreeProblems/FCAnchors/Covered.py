"""Print anchor IDs already covered by contemporary positive pattern records."""
import argparse
import json
from pathlib import Path
from Replay import HERE,WORK,read_masks,canonical


def covered():
    by_size={k:{} for k in range(8,15)}
    needed=dict()
    for folder in WORK.iterdir():
        if not folder.is_dir() or not folder.name.startswith(("p8","p9","p1")):
            continue
        for f in folder.glob("*.json"):
            r=json.loads(f.read_text())
            if r["status"]=="pass":
                needed[tuple(r["family"])]=True
    known=[]
    for line in (HERE.parent/"FCDual"/"Weights9.txt").read_text().splitlines():
        entries=list(map(int,line.split()))
        known.append(tuple(entries[11:]))
    for k in canonical(known):
        needed[k]=True
    for k in {len(f) for f in needed if len(f)<=14}:
        with (WORK/f"patterns{k}.txt").open() as fams,(WORK/f"coverage{k}.txt").open() as cov:
            for line,cl in zip(fams,cov,strict=True):
                f=tuple(map(int,line.split()[1:]))
                if f in needed:
                    z,*r=map(int,cl.split())
                    c=r[z]
                    assert len(r[z+1:])==c
                    by_size[k][f]=(set(r[:z]),set(r[z+1:]))
    a=set()
    b=set()
    for group in by_size.values():
        for x,y in group.values():
            a.update(x)
            b.update(y)
    return a,b


if __name__=="__main__":
    a,b=covered()
    (WORK/"skip13.txt").write_text(" ".join(map(str,sorted(b))))
    print(f"smaller witnesses cover {len(a)} fourteen-block and {len(b)} thirteen-block anchors")


