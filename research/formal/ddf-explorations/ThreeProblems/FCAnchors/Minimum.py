"""Check the minimum size of a spanning FC subfamily in the two anchor catalogues."""
import argparse
import gzip
from hashlib import sha256
import json
from pathlib import Path
import subprocess

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
SOURCE=HERE/"FiveBlockDeficiency.json.gz"


def pack():
    from FastScreen import rejection
    data=[]
    for line in (WORK/"patterns5.txt").read_text().splitlines():
        f=list(map(int,line.split()[1:]))
        assert len(f)==5 and all(0<g<512 and g.bit_count()==4 for g in f)
        cert=rejection(f)
        assert cert is not None
        cores,m=cert
        data.append(dict(family=f,extra=cores,multipliers=m))
    assert len(data)==973
    SOURCE.write_bytes(gzip.compress(json.dumps(data,separators=(",",":")).encode(),mtime=0))


def verify(recount):
    data=json.loads(gzip.decompress(SOURCE.read_bytes()))
    seen=set()
    if recount:
        import tempfile
        with tempfile.TemporaryDirectory(dir=WORK) as td:
            src=Path(td)/"patterns.txt"
            cov=Path(td)/"coverage.txt"
            subprocess.run([WORK/"SharedPatterns.exe",HERE.parent/"FCExact"/".build"/"o9_14.txt",
                HERE.parent/"FCExact"/".build"/"o9newA.txt","5",src,cov],check=True)
            ref={tuple(map(int,line.split()[1:])) for line in src.read_text().splitlines()}
    else:
        ref={tuple(map(int,line.split()[1:])) for line in (WORK/"patterns5.txt").read_text().splitlines()}
    for r in data:
        f=r["family"]
        t=tuple(f)
        assert t in ref and t not in seen
        seen.add(t)
        w=r["multipliers"]
        assert len(w)==9 and min(w)>=0 and max(w)>0
        sums=[0]*9
        for i,extra in enumerate(r["extra"]):
            assert extra==0 or extra&(1<<i)
            gen=[g for g in f if g&(1<<i)]+([extra] if extra else [])
            # This test is the full cube away from i and the upsets of gen.
            # It contains the generators and is closed under arbitrary pairwise union.
            members=[s for s in range(512) if not s&(1<<i) or any(s&g==g for g in gen)]
            assert all(g in members for g in f)
            for j in range(9):
                sums[j]+=w[i]*sum(1 if s>>j&1 else -1 for s in members)
        assert max(sums)<0
    assert seen==ref and len(seen)==973
    print("exactly verified",len(seen),"strictly deficient spanning five-block patterns",flush=True)


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("action",choices=("pack","verify"))
    p.add_argument("--recount",action="store_true")
    a=p.parse_args()
    if a.action=="pack":pack()
    else:verify(a.recount)

