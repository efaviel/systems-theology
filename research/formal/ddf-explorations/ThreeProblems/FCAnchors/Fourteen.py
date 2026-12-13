"""Pack or replay the complete positive and deficient partition of the fourteen-block list."""
import argparse
import gzip
import hashlib
import json
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
WORK=HERE/".build"
SOURCE=ROOT/"FCExact"/".build"/"o9_14.txt"
DIGEST="06dddd2cc4abcb3d484fccbc29a638b26be9cbc51520de2d9fff7a962f5874b1"
BUNDLE=HERE/"Fourteen.json.gz"


def anchors():
    assert hashlib.sha256(SOURCE.read_bytes()).hexdigest()==DIGEST
    out=[]
    for line in SOURCE.read_text().splitlines():
        n,*m=map(int,line.split())
        assert n==len(m)==len(set(m))==14
        out.append(m)
    assert len(out)==243
    return out


def pack():
    families=anchors()
    rows=[]
    for i,f in enumerate(families,1):
        candidates=[]
        for label in ("r14","r14b","r14c"):
            path=WORK/label/f"{i:04d}.json"
            if not path.exists():
                continue
            r=json.loads(path.read_text())
            assert r["family"]==f
            if r["status"]=="pass":
                tree=list(map(int,path.with_suffix(".tree").read_text().split()))
                candidates.append((len(tree),r["weights"],tree))
        if candidates:
            _,w,tree=min(candidates)
            rows.append(dict(i=i,family=f,weights=w,tree=tree))
    assert len(rows)==239
    serial=json.dumps(rows,separators=(",",":")).encode()
    BUNDLE.write_bytes(gzip.compress(serial,compresslevel=9,mtime=0))
    print("packed",len(rows),"positive anchors",sum(len(r["tree"]) for r in rows),"nodes",len(BUNDLE.read_bytes()),"bytes",flush=True)


def verify():
    families=anchors()
    pos=json.loads(gzip.decompress(BUNDLE.read_bytes()))
    neg=json.loads((HERE/"Deficient14.json").read_text())
    assert len(pos)==239 and len(neg)==4
    assert sorted([r["i"] for r in pos]+[r["anchor"] for r in neg])==list(range(1,244))
    for r in neg:
        f=r["family"]
        assert f==families[r["anchor"]-1]
        signed=[0]*9
        for w,h in r["holes"]:
            holes=int(h,16)
            assert type(w)==int and w>0 and 0<=holes<(1<<512)
            B={s for s in range(512) if not (holes>>s&1)}
            assert all((a|b) in B for a in B for b in B)
            assert all((a|g) in B for a in B for g in f)
            for i in range(9):
                signed[i]+=w*sum(1 if s>>i&1 else -1 for s in B)
        assert signed==r["sums"] and max(signed)<0
    tmp=WORK/"fourteen-replay.tree"
    total=0
    for r in pos:
        f,w,t=r["family"],r["weights"],r["tree"]
        assert f==families[r["i"]-1]
        assert len(w)==9 and min(w)>=0 and max(w)>0
        assert t and all(isinstance(x,int) and 0<=x<=512 for x in t)
        tmp.write_text("\n".join(map(str,t))+"\n",encoding="ascii")
        data=" ".join(map(str,[9,14,*f,*w]))
        z=subprocess.run([ROOT/"FCPositive"/".build"/"proof.exe","check",tmp],input=data,
                         text=True,capture_output=True,check=True)
        assert z.stdout.startswith(f"PASS nodes {len(t)} ")
        total+=len(t)
    print("verified",len(pos),"positive",len(neg),"deficient",total,"nodes",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("pack","verify"))
    if p.parse_args().action=="pack":
        pack()
    else:
        verify()


