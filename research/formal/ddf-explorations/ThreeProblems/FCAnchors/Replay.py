"""Independently replay positive witnesses and record their exact anchor coverage."""
from __future__ import annotations

import argparse
from collections import Counter
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
WORK=HERE/".build"
sys.dont_write_bytecode=True


def read_masks(path):
    data=[]
    for line in path.read_text(encoding="utf-8-sig").splitlines():
        n,*m=map(int,line.split())
        if n!=len(m) or len(set(m))!=n or any(x.bit_count()!=4 or not 0<x<512 for x in m):
            raise ValueError(f"invalid family in {path}")
        data.append(tuple(m))
    return data


def canonical(families):
    if not families:
        return []
    with tempfile.TemporaryDirectory(dir=WORK) as td:
        src,dst=Path(td)/"input.txt",Path(td)/"output.txt"
        src.write_text("".join(" ".join(map(str,[len(f),*f]))+"\n" for f in families),encoding="ascii")
        subprocess.run([WORK/"SharedPatterns.exe","--canonical",src,dst],capture_output=True,check=True)
        return read_masks(dst)


def replay(labels):
    # Every saved witness includes the input family, weights and compact tree.
    rows={}
    for label in labels:
        for path in sorted((WORK/label).glob("*.json")):
            rec=json.loads(path.read_text(encoding="utf-8"))
            if rec['status']!="pass":
                continue
            masks=tuple(rec["family"])
            tree=path.with_suffix(".tree")
            item=dict(masks=masks,weights=tuple(rec["weights"]),tree=list(map(int,tree.read_text().split())))
            if masks not in rows or len(item["tree"]) < len(rows[masks]["tree"]):
                rows[masks]=item
    assert rows
    cache=WORK/"replayed"
    cache.mkdir(exist_ok=True)
    out=[]
    ranked=sorted(rows.values(),key=lambda x:(len(x["masks"]),len(x["tree"]),x["masks"]))
    for i,rec in enumerate(ranked):
        f,w=rec["masks"],rec["weights"]
        key="_".join(map(str,f))+"-"+"_".join(map(str,w))
        chk=cache/(key+".json")
        if not chk.exists():
            job=cache/(key+".txt")
            job.write_text(" ".join(map(str,[9,*w,len(f),*f]))+"\n",encoding="ascii")
            proc=subprocess.run([ROOT/"FCDual"/".build"/"root.exe",job,"400000","1"],text=True,capture_output=True)
            if proc.returncode or not proc.stdout.startswith("PASS "):
                print("unconfirmed",f,proc.stdout[:90],flush=True)
                continue
            chk.write_text(json.dumps(dict(confirmation=proc.stdout.strip())),encoding="ascii")
        out.append(rec)
        if len(out)%20==0:
            print("independently replayed",len(out),"of",len(ranked),flush=True)
    return out


def summarise(rows):
    known=[]
    for line in (ROOT/"FCDual"/"Weights9.txt").read_text(encoding="utf-8-sig").splitlines():
        n,*data=map(int,line.split())
        known.append(tuple(data[n+1:]))
    ckeys=canonical([*known,*(r["masks"] for r in rows)])
    cmap={}
    needed=set(ckeys)
    for k in {len(f) for f in needed if len(f)<=14}:
        with (WORK/f"patterns{k}.txt").open() as masks,(WORK/f"coverage{k}.txt").open() as coverage:
            for fline,line in zip(masks,coverage,strict=True):
                f=tuple(map(int,fline.split()[1:]))
                if f not in needed:
                    continue
                width,*rest=map(int,line.split())
                x=rest[:width]
                count,*y=rest[width:]
                assert len(y)==count
                cmap[f]=(x,y)
    old=[set(),set()]
    for key in ckeys[:len(known)]:
        for left,right in zip(old,cmap.get(key,([],[]))):
            left.update(right)
    new=[set(),set()]
    for row,key in zip(rows,ckeys[len(known):],strict=True):
        ids=cmap[key]
        for k,covered in enumerate(ids):
            new[k].update(covered)
        row["anchors14"],row["anchors13"]=ids
    # Compact, portable replay bundle, with the original 1-based catalogue IDs.
    blob=json.dumps(rows,separators=(",",":")).encode()
    (HERE/"Witnesses.json.gz").write_bytes(gzip.compress(blob,compresslevel=9,mtime=0))
    (HERE/"Weights9.txt").write_text("".join(" ".join(map(str,[9,*r["weights"],len(r["masks"]),*r["masks"]]))+"\n"
        for r in rows),encoding="ascii")
    report=dict(confirmed=len(rows),by_size=dict(Counter(len(r["masks"]) for r in rows)),
                covered14=sorted(new[0]),covered13=sorted(new[1]),previous14=sorted(old[0]),previous13=sorted(old[1]),
                additional14=sorted(new[0]-old[0]),additional13=sorted(new[1]-old[1]))
    (HERE/"Coverage.json").write_text(json.dumps(report,indent=1),encoding="ascii")
    print("covered",*[len(x) for x in new],"additional",*(len(x-y) for x,y in zip(new,old)),"old",*[len(x) for x in old],flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("labels",nargs="+")
    a=p.parse_args()
    summarise(replay(a.labels))

