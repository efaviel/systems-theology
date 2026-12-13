"""Generate the exact flow trace expected by FCBulk for a chosen anchor witness."""
import argparse
import json
from pathlib import Path
import subprocess
import sys

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/"FCPositive"))
from TraceReplay import check


def main():
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("record",type=Path)
    p.add_argument("mode",type=int,default=4,nargs="?")
    r=p.parse_args()
    row=json.loads(r.record.read_text())
    assert row["status"]=="pass"
    label=r.record.parent.name+"-"+r.record.stem
    target=WORK/"traces"
    target.mkdir(exist_ok=True)
    tree=target/(label+".tree")
    raw=target/(label+".json")
    g,w=row["family"],row["weights"]
    inp=" ".join(map(str,[9,len(g),*g,*w]))
    exe=HERE.parent/"FCPositive"/".build"/"proof.exe"
    a=subprocess.run([exe,"search",tree,"300000",str(r.mode)],input=inp,capture_output=True,text=True,check=True)
    assert a.stdout.startswith("PASS ")
    b=subprocess.run([exe,"trace",tree,raw],input=inp,capture_output=True,text=True,check=True)
    result=check(json.loads(raw.read_bytes()))
    print(label,a.stdout.strip(),b.stdout.strip(),result,raw.stat().st_size,flush=True)


if __name__=="__main__":
    main()

