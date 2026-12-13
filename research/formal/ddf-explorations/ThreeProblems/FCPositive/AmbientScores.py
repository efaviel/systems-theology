"""Rebuild the three small old-support terminal certificates for the exceptional cylinders."""
from pathlib import Path
import os
import json
import subprocess
import sys

HERE=Path(__file__).resolve().parent
WORK=HERE/".build"
sys.dont_write_bytecode=True
sys.path.insert(0,str(HERE.parent/"FCDesign"))
import ScoreProofs as scores
from TraceReplay import check

MODELS=[("PairStar",[7,11,19],[3,3,2,2,2]),("MatchingStar",[7,25,97],[2,1,1,1,1,1,1]),
        ("AdjacentDouble",[7,28,35,88],[3,3,4,3,3,2,2])]

def main():
    inputs=[HERE/n for n in ("AmbientProof.cpp","proof.cpp","FlowTrace.hpp")]
    exe=WORK/"ambient-proof.exe"
    if not exe.exists() or exe.stat().st_mtime<max(p.stat().st_mtime for p in inputs):
        subprocess.run(["clang++","-std=c++20","-O3","AmbientProof.cpp","-o",exe],cwd=HERE,
                       env=os.environ|{"TEMP":str(WORK),"TMP":str(WORK)},check=True)
    mono=scores.load_adjusted("Monotone","    prices = [sum(w if (s>>i)&1 else -w for i,w in enumerate(weights)) for s in range(size)]")
    pack=scores.load_adjusted("GeneratePieces","    q=[sum(x if s>>j&1 else -x for j,x in enumerate(w)) for s in range(N)]")
    result=["import FCDesign.RobustKernel\nimport FCStructure.CommonSlice\n"]
    for i,(name,A,w) in enumerate(MODELS):
        n=len(w);N=1<<n; total=sum(w)
        trace=WORK/f"ambient{i}.json"
        subprocess.run([exe,str(i),WORK/f"ambient{i}.tree",trace],check=True)
        data=json.loads(trace.read_bytes())
        assert data["n"]==n and data["family"]==A and data["weights"]==w
        data["prices"]=[sum(v if s>>k&1 else -v for k,v in enumerate(w))+(s==0)-(s==N-1) for s in range(N)]
        stats=check(data,data["prices"])
        data["nodes"]=[[token,[key+2*N*N*v for key,v in inc]] for token,inc in mono.compact(data)]
        parts=pack.analyze(data,1400)
        src=scores.source_text(0,data,parts)
        src=src[src.index("/-!"):].replace("A signed transfer certificate for one robust triple family.","Terminal score on the old support of the "+name+" cylinder.")
        src=src.replace("FCDesign.Score00",f"FCPositive.Ambient.{name}")
        src=src.replace("  RobustKernel.checked","  FCDesign.RobustKernel.checked")
        start=src.index("abbrev signed :=")
        end=src.index("\ntheorem certified",start)
        src=src[:start]+f"""abbrev oldWeight (i : Fin {n}) := pointWeight weights i.val

abbrev baseScore (s : Finset (Fin {n})) : ℤ := ThreeProblems.FCStructure.share oldWeight s

abbrev signed (s : Finset (Fin {n})) : ℤ :=
  baseScore s + (if s = ∅ then 1 else 0) - (if s = Finset.univ then 1 else 0)
"""+src[end:]
        tag=f"end FCPositive.Ambient.{name}"
        src=src.replace(tag,f"""theorem terminal (D : Family (Fin {n})) (h : StableTest (maskFamily {n} generators) D) :
    (if Finset.univ ∈ D then 1 else 0 : ℤ) - (if ∅ ∈ D then 1 else 0) ≤ ∑ s ∈ D, baseScore s := by
  have old := certified D h
  simp only [signed, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_ite_eq'] at old
  omega

theorem spans : ∀ i : Fin {n}, ∃ E ∈ maskFamily {n} generators, i ∈ E := by decide +kernel

theorem nonempty : (maskFamily {n} generators).Nonempty := by decide +kernel

theorem total : ∑ i, oldWeight i = {total} := by decide +kernel

theorem rootPoint : ThreeProblems.FCStructure.CommonLift.RootPoint (maskFamily {n} generators) oldWeight :=
  ThreeProblems.FCStructure.CommonLift.rootPoint_of_top_bottom spans terminal

#print axioms rootPoint

{tag}""")
        result.append(src)
        print(name,stats,"old weight total",total,flush=True)
    out="\n".join(result);p=HERE/"AmbientScores.lean"
    if not p.is_file() or p.read_text(encoding="utf-8")!=out:p.write_text(out,encoding="utf-8")

if __name__=="__main__":
    main()
