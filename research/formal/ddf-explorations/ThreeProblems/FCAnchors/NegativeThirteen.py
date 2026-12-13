"""Find and exactly replay deficient witnesses among directly tested thirteen-block anchors."""
import gzip
import json
from pathlib import Path
from Deficient import certificate,verify
from TestWeights import ROOT as HERE,WORK,load


def run():
    cases=load(HERE.parent/"FCExact"/".build"/"o9newA.txt")
    folders=[WORK/"r13",WORK/"r13b",WORK/"r13c"]
    out=WORK/"negative13"
    out.mkdir(exist_ok=True)
    for folder in folders:
        for file in sorted(folder.glob("*.json")):
            row=json.loads(file.read_text())
            if row["status"]!="screen":
                continue
            i=int(file.stem)
            target=out/file.name
            f=cases[i-1]
            assert f==tuple(row["family"])
            if target.exists():
                continue
            found=certificate(f)
            if found:
                verify(found)
                target.write_text(json.dumps(dict(anchor=i,**found)))
                print("deficient",i,found["sums"],flush=True)
    records=[json.loads(f.read_text()) for f in sorted(out.glob("*.json"))]
    if records:
        (HERE/"Deficient13.json.gz").write_bytes(gzip.compress(json.dumps(records,separators=(",",":")).encode(),mtime=0))
    print("deficient total",len(records),flush=True)


if __name__=="__main__":
    run()

