"""Prepare matrix transfer proofs from frozen nine-point source records."""
import argparse
import ctypes
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
ROOT=HERE.parent
WORK=HERE/".build"/"matrix"
sys.dont_write_bytecode=True
sys.path[:0]=[str(ROOT/"FCBulk"),str(ROOT/"FCDual"),str(ROOT/"FCPositive")]
from Batches import produce
from Collect import encode_flow


def prepare(k,j,record,mode,cutoff,emit,name=None,piece_budget=0,checkpoints=False):
    name=name or f"Matrix{k}Source{j}"
    WORK.mkdir(exist_ok=True)
    cache=WORK/f"{name}.mode{mode}.json.gz"
    family=record["family"]
    weights=record["weights"]
    if cache.exists():
        cert=json.loads(gzip.decompress(cache.read_bytes()))
        assert cert["family"]==family and cert["weights"]==weights
    else:
        with tempfile.TemporaryDirectory(dir=WORK) as tmp:
            folder=Path(tmp)
            tree=folder/"tree.txt"
            data=folder/"raw.json"
            exe=ROOT/"FCPositive"/".build"/"proof.exe"
            inp=" ".join(map(str,[9,len(family),*family,*weights]))
            if mode<0:
                tree.write_text("\n".join(map(str,record["tree"])),encoding="ascii")
            else:
                run=subprocess.run([exe,"search",tree,"1000000",str(mode)],input=inp,text=True,capture_output=True,check=True)
                assert run.stdout.startswith("PASS ")
                if len(tree.read_bytes().split())>len(record["tree"]):
                    tree.write_text("\n".join(map(str,record["tree"])),encoding="ascii")
            subprocess.run([exe,"trace",tree,data],input=inp,text=True,capture_output=True,check=True)
            cert=encode_flow(9,family,weights,json.loads(data.read_bytes()))
            cache.write_bytes(gzip.compress(json.dumps(cert,separators=(",",":")).encode(),compresslevel=4,mtime=0))
    code,counts=produce(cert,"ThreeProblems.FCAnchors."+name,cutoff,True,piece_budget,checkpoints)
    if emit:
        (HERE/f"{name}.lean").write_text(code,encoding="utf-8")
    else:
        (WORK/f"{name}.lean.gz").write_bytes(gzip.compress(code.encode("utf-8"),compresslevel=4,mtime=0))
    print(k,j,"nodes",len(cert["tree"]),"bytes",len(code),dict(counts),"targets",len(record["maps"]),flush=True)


def main():
    ctypes.windll.kernel32.SetPriorityClass(ctypes.windll.kernel32.GetCurrentProcess(),0x4000)
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("size",type=int,choices=(13,14))
    p.add_argument("indices",type=int,nargs="+")
    p.add_argument("--mode",type=int,default=6,help="negative uses the exact frozen decision tree")
    p.add_argument("--cutoff",type=int,default=3)
    p.add_argument("--emit",action="store_true")
    p.add_argument("--piece-budget",type=int,default=0)
    opts=p.parse_args()
    records=json.loads(gzip.decompress((HERE/f"Anchors{opts.size}.json.gz").read_bytes()))["records"]
    for j in opts.indices:
        prepare(opts.size,j,records[j],opts.mode,opts.cutoff,opts.emit,piece_budget=opts.piece_budget)


if __name__=="__main__":
    main()
