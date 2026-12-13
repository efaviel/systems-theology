"""Rebuild and verify the nine-point claw's terminal signed-score certificate."""
from pathlib import Path
import json
import os
import subprocess
import sys

BASE=Path(__file__).resolve().parent
WORK=BASE/".build"
sys.path.insert(0,str(BASE.parent/"FCDesign"))
sys.dont_write_bytecode=True
import ScoreProofs as signed_proofs

from TraceReplay import check as check_paths

def main():
    WORK.mkdir(exist_ok=True)
    exe=WORK/"claw-positive.exe"
    inputs=[BASE/"ClawProof.cpp",BASE/"proof.cpp",BASE/"FlowTrace.hpp"]
    env=os.environ | {"TEMP":str(WORK),"TMP":str(WORK)}
    if not exe.is_file() or exe.stat().st_mtime < max(p.stat().st_mtime for p in inputs):
        subprocess.run(["clang++","-std=c++20","-O3","ClawProof.cpp","-o",exe],cwd=BASE,env=env,check=True)
    raw=WORK/"claw6.json"
    subprocess.run([exe,"6",WORK/"claw6.tree",raw],check=True)
    data=json.loads(raw.read_bytes())
    assert data["n"]==9 and data["family"]==[7,25,98,388]
    assert data["weights"]==[2,2,2,1,1,1,1,1,1]
    data["prices"]=[sum(w if s>>i&1 else -w for i,w in enumerate(data["weights"]))
                    +(s==0)-(s==511) for s in range(512)]
    print("independent paths",check_paths(data,data["prices"]),flush=True)
    mono=signed_proofs.load_adjusted("Monotone","    prices = [sum(w if (s>>i)&1 else -w for i,w in enumerate(weights)) for s in range(size)]")
    pack=signed_proofs.load_adjusted("GeneratePieces","    q=[sum(x if s>>j&1 else -x for j,x in enumerate(w)) for s in range(N)]")
    N=512
    data["nodes"]=[[token,[key+2*N*N*v for key,v in inc]] for token,inc in mono.compact(data)]
    parts=pack.analyze(data,1900)
    source=signed_proofs.source_text(0,data,parts)
    source=source.replace("import FCStructure.RobustScore\n","")
    source=source.replace("A signed transfer certificate for one robust triple family.","A checked terminal inequality for the nine-point plain claw.")
    source=source.replace("FCDesign.Score00","FCPositive.Claw")
    source=source.replace("  RobustKernel.checked","  FCDesign.RobustKernel.checked")
    start=source.index("abbrev signed :=")
    stop=source.index("\ntheorem certified",start)
    source=source[:start]+"""abbrev baseScore (s : Finset (Fin 9)) : ℤ :=
  ThreeProblems.FCStructure.share (fun i : Fin 9 => pointWeight weights i.val) s

abbrev signed (s : Finset (Fin 9)) : ℤ :=
  baseScore s + (if s = ∅ then 1 else 0) - (if s = Finset.univ then 1 else 0)
"""+source[stop:]
    source=source.replace("end FCPositive.Claw",'''theorem terminal (B : Family (Fin 9)) (h : StableTest (maskFamily 9 generators) B) :
    (if Finset.univ ∈ B then 1 else 0 : ℤ) - (if ∅ ∈ B then 1 else 0) ≤
      ∑ s ∈ B, baseScore s := by
  have hs := certified B h
  simp only [signed, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq'] at hs
  omega

#print axioms terminal

end FCPositive.Claw''')
    output=BASE/"ClawTerminal.lean"
    if not output.is_file() or output.read_text(encoding="utf-8")!=source:
        output.write_text(source,encoding="utf-8")
    print("signed moves",sum(len(xs) for _,xs in data["nodes"]),"pieces",len(parts),flush=True)

if __name__=="__main__":
    main()

