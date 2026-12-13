"""Reconstruct the stronger two-layer claw inequality from exact signed paths."""
import json
import os
from pathlib import Path
import subprocess
import sys

ROOT=Path(__file__).resolve().parent
WORK=ROOT/".build"
sys.dont_write_bytecode=True
sys.path.insert(0,str(ROOT.parent/"FCDesign"))
import ScoreProofs as signed_proofs
from TraceReplay import check

def main():
    WORK.mkdir(exist_ok=True)
    exe=WORK/"claw-layers.exe"
    inputs=[ROOT/n for n in ("ClawCompatible.cpp","proof.cpp","FlowTrace.hpp")]
    if not exe.exists() or exe.stat().st_mtime<max(f.stat().st_mtime for f in inputs):
        subprocess.run(["clang++","-std=c++20","-O3","ClawCompatible.cpp","-o",exe],
            cwd=ROOT,env=os.environ|{"TEMP":str(WORK),"TMP":str(WORK)},check=True)
    trace=WORK/"closs-1-2.json"
    tree=WORK/"closs-1-2.tree"
    if "--fresh" in sys.argv or not trace.is_file():
        subprocess.run([exe,"1","2","0","5000",tree,trace],check=True)
    data=json.loads(trace.read_bytes())
    assert data["n"]==10 and data["family"]==[7,25,98,388,519,537,610,900]
    assert data["weights"]==[2,2,2,1,1,1,1,1,1,23]
    old=data["weights"][:9]
    data["prices"]=[-2 if s<512 else 2+sum(w if s>>i&1 else -w for i,w in enumerate(old)) for s in range(1024)]
    print("independent paths",check(data,data["prices"]),flush=True)
    mono=signed_proofs.load_adjusted("Monotone","    prices = [sum(w if (s>>i)&1 else -w for i,w in enumerate(weights)) for s in range(size)]")
    pack=signed_proofs.load_adjusted("GeneratePieces","    q=[sum(x if s>>j&1 else -x for j,x in enumerate(w)) for s in range(N)]")
    N=1024
    data["nodes"]=[[token,[key+2*N*N*v for key,v in inc]] for token,inc in mono.compact(data)]
    parts=pack.analyze(data,1050)
    source=signed_proofs.source_text(0,data,parts)
    source=source.replace("import FCStructure.RobustScore\n","")
    source=source.replace("A signed transfer certificate for one robust triple family.","A signed certificate bounding losses between compatible claw slices.")
    source=source.replace("FCDesign.Score00","FCPositive.ClawGap")
    source=source.replace("  RobustKernel.checked","  FCDesign.RobustKernel.checked")
    start=source.index("abbrev signed :=")
    stop=source.index("\ntheorem certified",start)
    source=source[:start]+"""abbrev oldWeight (i : Fin 10) : ℕ := if i.val < 3 then 2 else if i.val < 9 then 1 else 0

def signed (s : Finset (Fin 10)) : ℤ :=
  if (9 : Fin 10) ∈ s then 2 + ThreeProblems.FCStructure.share oldWeight s else -2
"""+source[stop:]
    dest=ROOT/"ClawGap.lean"
    if not dest.is_file() or dest.read_text(encoding="utf-8")!=source:
        dest.write_text(source,encoding="utf-8")
    print("signed transfers",sum(len(xs) for _,xs in data["nodes"]),"parts",len(parts),"source bytes",len(source),flush=True)

if __name__=="__main__":
    main()
