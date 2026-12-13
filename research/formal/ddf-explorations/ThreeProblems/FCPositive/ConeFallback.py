"""Generate kernel proofs for eight-point rows requiring a branching certificate."""
from pathlib import Path
import argparse
import re
import sys

ROOT=Path(__file__).resolve().parent
SHARED=ROOT.parent/"FCBulk"
sys.dont_write_bytecode=True
sys.path[:0]=list(map(str,[SHARED,ROOT,ROOT.parent/"FCDual"]))
from Bundle import export_row

def build(index):
    subject=SHARED/".build"/"trees"/f"{index:04d}.json.gz"
    if not subject.is_file():
        raise FileNotFoundError(subject)
    tag=f"ConeFallback{index:04d}"
    code=export_row(index,1750).replace(f"FCBulk.Checked{index:04d}",f"FCPositive.{tag}")
    src="import FCPositive.Signed\n\nset_option maxRecDepth 200000\nset_option maxHeartbeats 0\n\n"+code
    dest=ROOT/(tag+".lean")
    if not dest.is_file() or dest.read_text(encoding="utf-8")!=src:
        dest.write_text(src,encoding="utf-8")
    print(tag,len(src),flush=True)

def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("indices",nargs="*",type=int)
    args=parser.parse_args()
    ids=args.indices
    if not ids:
        logs=[SHARED/".build"/name for name in ("cones.log","cone-upper.log")]
        text="\n".join(p.read_text(encoding="utf-8") for p in logs if p.is_file())
        ids=sorted({int(m.group(1)) for m in re.finditer(r"^(\d+)\s+NO\b",text,re.M)}-{344,1283})
    for i in ids:
        build(i)

if __name__=="__main__":
    main()
