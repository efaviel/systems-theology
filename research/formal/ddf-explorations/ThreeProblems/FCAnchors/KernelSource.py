"""Emit a bounded Lean transfer-tree proof for one source in an anchor bundle."""
import argparse
import gzip
import json
from pathlib import Path
import subprocess
import sys
import tempfile

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
ROOT=HERE.parent
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT/"FCPositive"))
import GeneratePieces
from Monotone import compact
from TraceReplay import check


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("size",type=int,choices=(13,14))
    p.add_argument("index",type=int)
    p.add_argument("--mode",type=int,default=6)
    p.add_argument("--piece",type=int,default=1800)
    args=p.parse_args()
    bundle=json.loads(gzip.decompress((HERE/f"Anchors{args.size}.json.gz").read_bytes()))
    assert 0<=args.index<len(bundle["records"])
    r=bundle["records"][args.index]
    family,w=r["family"],r["weights"]
    inp=" ".join(map(str,[9,len(family),*family,*w]))
    name=f"Anchor{args.size}Source{args.index}"
    with tempfile.TemporaryDirectory(dir=WORK) as td:
        tmp=Path(td)
        exe=ROOT/"FCPositive"/".build"/"proof.exe"
        tree=tmp/"small.tree"
        raw=tmp/"raw.json"
        run=subprocess.run([exe,"search",tree,"500000",str(args.mode)],input=inp,text=True,check=True,capture_output=True)
        assert run.stdout.startswith("PASS ")
        subprocess.run([exe,"trace",tree,raw],input=inp,text=True,check=True,capture_output=True)
        d=json.loads(raw.read_bytes())
        assert d["n"]==9 and d["family"]==family and d["weights"]==w
        nodes,_,_=check(d)
        transfers=compact(d)
        d["nodes"]=[[t,[key+2*(1<<18)*amount for key,amount in changes]] for t,changes in transfers]
        (tmp/"transfer01.json").write_text(json.dumps(d,separators=(",",":")),encoding="ascii")
        GeneratePieces.BASE=tmp
        GeneratePieces.BUILD=tmp
        GeneratePieces.generate(1,args.piece)
        source=(tmp/"Fragment01.lean").read_text(encoding="utf-8")
        source=source.replace("import FCPositive.Subjects","")
        source=source.replace("FCPositive.Transfer01",f"FCPositive.{name}")
        source=source.replace("Generated signed flow certificate for the nine-point pattern numbered 1.",
                              f"Signed flow certificate for source {args.index} of the {args.size}-block anchor table.")
        original="abbrev generators := ninePatterns (1 : Fin 13)"
        assert original in source
        source=source.replace(original,"def generators : List Nat := ["+",".join(map(str,family))+"]")
        dst=HERE/f"{name}.lean"
        dst.write_text(source,encoding="utf-8")
        print(name,"nodes",nodes,"moves",sum(len(z) for _,z in transfers),"bytes",dst.stat().st_size,flush=True)


if __name__=="__main__":
    main()

