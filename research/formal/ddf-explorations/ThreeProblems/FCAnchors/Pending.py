"""Identify thirteen-block rows still requiring a positive or negative certificate."""
from pathlib import Path
import json
from Portfolio import WORK, OFFSET,sources


def run():
    rec=sources()
    cover=0
    for k,w,t in rec.values():
        cover|=k
    positive={i for i in range(1,3804) if cover>>(i+OFFSET)&1}
    negative={int(f.stem) for f in (WORK/"negative13").glob("*.json")}
    assert not (positive & negative)
    missed=set(range(1,3804))-positive-negative
    pending=[]
    screened=[]
    for i in sorted(missed):
        status=[]
        for folder in ("r13","r13b","r13c","r13finish"):
            p=WORK/folder/f"{i:04d}.json"
            if p.exists():
                status.append(json.loads(p.read_text())["status"])
        if any(s in ("budget","retry") for s in status):
            pending.append(i)
        elif "screen" in status:
            screened.append(i)
    for s,x in (("missing13",missed),("deep13",pending),("screen13",screened)):
        (WORK/f"{s}.txt").write_text(" ".join(map(str,sorted(x))),encoding="ascii")
    print("positive",len(positive),"negative",len(negative),"missing",len(missed),"deep",pending,"screen",screened,flush=True)


if __name__=="__main__":
    run()

