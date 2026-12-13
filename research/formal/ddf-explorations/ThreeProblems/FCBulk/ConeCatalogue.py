"""Emit compact integer proofs for the foundation and supplement registries."""

import argparse
import gzip
import json
import os
import sys
from pathlib import Path

sys.dont_write_bytecode=True
from Collect import HERE,WORK,BASE
from Priority import index

SEEDS=(346,354,638,651,945)
SIGNED_FALLBACKS=(344,1234,1266,1277,1278,1279,1280,1281,1282,1283)
STANDALONE={751:"Seed0751"}
PROVED={
    1:("FCDual.WeightCase0001","_root_.FCDual.WeightCase0001.positive"),
    344:("FCBulk.SevenRows00","_root_.FCBulk.Checked0344.positive"),
    1165:("FCBulk.RegularRows","_root_.FCBulk.Checked1165.positive"),
    1239:("FCBulk.RegularRows","_root_.FCBulk.Checked1239.positive"),
    1283:("FCBulk.EightLargest","_root_.FCBulk.Checked1283.positive"),
    1284:("FCDual.WeightCase1284","_root_.FCDual.WeightCase1284.positive"),
}


def natlist(items):
    return "["+",".join(map(str,items))+"]"


def write_source(file,text):
    if file.is_file() and file.read_text(encoding="utf-8")==text:
        return
    pending=file.with_name(f".{file.stem}.{os.getpid()}.tmp")
    pending.write_text(text,encoding="utf-8")
    try:
        pending.replace(file)
    finally:
        pending.unlink(missing_ok=True)


def term_list(moves):
    for r in moves:
        if len(r)==3:
            a,g,k=r
            yield (a,a|g,a|g,k)
        else:
            yield tuple(r)


def row_source(i,file):
    record=json.loads(gzip.decompress(file.read_bytes()))
    n,f,w=record["n"],record["family"],record["weights"]
    ts=list(term_list(record["moves"]))
    amountbits=max(k.bit_length() for a,b,v,k in ts)
    width=(4*sum(k for a,b,v,k in ts)+sum(w)).bit_length()
    bits=3*n+amountbits
    data=sum((a+(b<<n)+(v<<(2*n))+(k<<(3*n)))<<(bits*j) for j,(a,b,v,k) in enumerate(ts))
    return f"""namespace FCBulk.Cone{i:04d}
open ThreeProblems.FCBulk.ConeRadix
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def generators : List Nat := {natlist(f)}
private def weights : List Nat := {natlist(w)}
private def terms : List ThreeProblems.FCAnchors.UnionCone.Term :=
  coneTerms% {n} {amountbits} {len(ts)} {data:#x}

theorem positive : ¬HasDeficientExtension (ThreeProblems.FCDual.maskFamily {n} generators) :=
  forces (width := {width}) (w := weights) (ts := terms) (by decide +kernel)
end FCBulk.Cone{i:04d}
"""


def groups(size=28):
    chosen=set(SEEDS)|set(PROVED)
    five,rest=index()
    plan={"ConeSeeds":list(SEEDS),"ConePriorProofs":sorted(PROVED)}
    for name,ids in (("ConeFive",five),("ConeOther",rest),("ConeSeven",range(1,345)),
                     ("ConeEight",range(345,1284)),("ConeSupplement",range(1284,2700))):
        needed=[i for i in ids if i not in chosen]
        for k in range(0,len(needed),size):
            plan[f"{name}{k//size:02d}"]=needed[k:k+size]
        chosen.update(needed)
    if chosen!=set(range(1,2700)) or sum(map(len,plan.values()))!=2699:
        raise ValueError("inconsistent positive row partition")
    return plan


def group_body(name,ids,missed):
    sources=["FCBulk.ConeRadix","FCBulk.ConeRegistry"]
    chunks=[]
    proofs=[]
    for i in ids:
        file=WORK/"cones"/f"{i:04d}.json.gz"
        if i in PROVED:
            module,theorem=PROVED[i]
            sources.append(module)
        elif i in STANDALONE:
            sources.append("FCBulk."+STANDALONE[i])
            theorem=f"_root_.FCBulk.Cone{i:04d}.positive"
        elif file.is_file():
            chunks.append(row_source(i,file))
            theorem=f"_root_.FCBulk.Cone{i:04d}.positive"
        elif i in missed:
            module=f"FCPositive.ConeFallback{i:04d}"
            sources.append(module)
            theorem="_root_."+module+".positive"
        else:
            return None
        proofs.append(theorem)
    parts=[]
    proof="noSources"
    for t in reversed(proofs):
        proof=f"(addSource {t}\n    {proof})"
    parts+=[f"namespace ThreeProblems.FCBulk.{name}",f"def ids : List Nat := {natlist(ids)}",
            f"theorem checked : goodSources ids :=\n  {proof}","#print axioms checked",
            f"end ThreeProblems.FCBulk.{name}",""]
    return sources,chunks,parts


def write_standalone(i):
    rows=WORK/"cones"/f"{i:04d}.json.gz"
    if not rows.is_file():
        return
    text="\n".join(["import FCBulk.ConeRadix","","set_option maxRecDepth 200000",
                    "set_option maxHeartbeats 0","",row_source(i,rows),
                    f"#print axioms FCBulk.Cone{i:04d}.positive",""])
    write_source(HERE/(STANDALONE[i]+".lean"),text)


def packages(plan):
    """Keep the early regression objects independent, then amortize imports."""
    out={s:[s] for s in ("ConeSeeds","ConePriorProofs","ConeFive00","ConeSeven00")}
    out["ConeEightPack00"]=[f"ConeEight{j:02d}" for j in range(4)]
    for prefix in ("ConeFive","ConeOther","ConeSeven","ConeEight","ConeSupplement"):
        assigned={g for members in out.values() for g in members}
        pending=[s for s in plan if s.startswith(prefix) and s not in assigned]
        limit=16 if prefix in ("ConeEight","ConeSupplement") else 4
        tag="Volume" if limit==16 else "Pack"
        for start in range(0,len(pending),limit):
            out[f"{prefix}{tag}{start//limit:02d}"]=pending[start:start+limit]
    return out


def write_package(pack,members,plan,missed):
    src=[]
    sections=[]
    numerical=[]
    settings=["","set_option maxRecDepth 200000","set_option maxHeartbeats 0",""]
    needs_signed=any(i in missed and i not in PROVED for m in members for i in plan[m])
    for m in members:
        body=group_body(m,plan[m],missed)
        if body is None:
            return False
        imports,rows,info=body
        src.extend(imports)
        if needs_signed:
            numerical+=rows
            sections.append("\n".join(settings+info))
        else:
            sections.append("\n".join(settings+rows+info))
    if needs_signed:
        facts=pack+"Data"
        write_source(HERE/(facts+".lean"),"\n".join(["import FCBulk.ConeRadix"]+settings+numerical))
        src.insert(0,"FCBulk."+facts)
    complete="\n".join(["import "+j for j in dict.fromkeys(src)]+sections)
    write_source(HERE/(pack+".lean"),complete)
    return True


def selected(plan,mode):
    if mode=="seven":
        return [k for k in plan if k=="ConePriorProofs" or k.startswith("ConeSeven")]
    return [k for k in plan if k in ("ConeSeeds","ConePriorProofs") or k.startswith("ConeFive") or
            (mode in ("priority","eight","supplement","all") and k.startswith("ConeOther")) or
            (mode=="eight" and k.startswith("ConeEight")) or
            (mode=="supplement" and k.startswith("ConeSupplement")) or mode=="all"]


def aggregate(plan,mode):
    names=selected(plan,mode)
    title={"five":"ConeDegreeFive","priority":"ConePriority","all":"ConeAll",
           "seven":"ConeSevenFoundation","eight":"ConeEightFoundation","supplement":"ConeSupplementFoundation"}[mode]
    indexes={"five":"degreeFiveEightIDs","priority":"smallEightIDs","all":"(List.range' 1 2699)",
             "seven":"(List.range' 1 344)","eight":"(List.range' 345 939)",
             "supplement":"(List.range' 1284 1416)"}[mode]
    available=packages(plan)
    owners={g:p for p,gs in available.items() for g in gs}
    imports=list(dict.fromkeys(owners[name] for name in names))
    ids=names[-1]+".ids"
    for name in reversed(names[:-1]):
        ids=f"({name}.ids ++ {ids})"
    interface="ConeBits" if mode in ("all","eight","supplement") else "ConeOrder"
    parts=["import FCBulk."+interface]+["import FCBulk."+name for name in imports]+["",f"namespace ThreeProblems.FCBulk.{title}",
        "set_option maxRecDepth 200000","set_option maxHeartbeats 0","",
        "private def available : List Nat := "+ids,"",
        "private theorem available_checked : goodSources available :="]
    proof=names[-1]+".checked"
    for s in reversed(names[:-1]):
        proof=f"joinSources {s}.checked ({proof})"
    parts+=["  "+proof,""]
    if mode=="all":
        parts+=["private theorem included : rowsIncluded (List.range' 1 2699) available = true := by decide +kernel",
                "theorem checked : goodSources (List.range' 1 2699) := maskedSources available_checked included"]
    elif mode=="supplement":
        parts+=[f"private theorem included : rowsIncluded {indexes} available = true := by decide +kernel",
                f"theorem indexed : goodSources {indexes} := maskedSources available_checked included",
                "theorem checked (A : List Nat) (hm : A ∈ supplement) :",
                "    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension",
                "      (ThreeProblems.FCDual.maskFamily 8 A) := by",
                "  obtain ⟨i,hi,rfl⟩ := Array.mem_iff_getElem.mp hm",
                "  have ie : i < 1416 := hi",
                "  have h := sourceOnEight (i := 1284+i) (by omega)",
                "    (indexed _ (List.mem_range'.mpr ⟨i,ie,by simp⟩))",
                "  simpa [smallEightRow,show ¬1284+i<1284 by omega,Array.getElem?_eq_getElem hi] using h"]
    elif mode in ("seven","eight"):
        if mode=="seven":
            parts+=[f"private theorem included : {indexes}.all (fun i => available.contains i) = true := by decide +kernel",
                    f"theorem indexed : goodSources {indexes} := fun i hi =>",
                    "  available_checked i (List.contains_iff_mem.mp (List.all_eq_true.mp included i hi))"]
        else:
            parts+=[f"private theorem included : rowsIncluded {indexes} available = true := by decide +kernel",
                    f"theorem indexed : goodSources {indexes} := maskedSources available_checked included"]
        label,ground,lemma=("Seven",7,"foundation_seven_of_seven") if mode=="seven" else ("Eight",8,"foundation_eight_of_eight")
        parts+=[f"theorem checked (A : List Nat) (hm : A ∈ FCExact.{label}.positive) :",
                "    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension",
                f"      (ThreeProblems.FCDual.maskFamily {ground} A) := {lemma} indexed A hm"]
    else:
        parts+=[f"private theorem contained : {indexes}.all (fun i => available.contains i) = true := by decide +kernel",
                f"theorem checked (i : Nat) (hi : i ∈ {indexes}) :",
                "    ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension",
                "      (ThreeProblems.FCDual.maskFamily 8 (smallEightRow i)) :=",
                "  selectedEight available_checked contained (by decide +kernel) i hi"]
    parts+=["","#print axioms checked",f"end ThreeProblems.FCBulk.{title}",""]
    write_source(HERE/(title+".lean"),"\n".join(parts))


if __name__=="__main__":
    p=argparse.ArgumentParser(description=__doc__)
    p.add_argument("--name",nargs="+",default=[])
    p.add_argument("--ready",action="store_true")
    p.add_argument("--aggregate",choices=["all","priority","five","seven","eight","supplement"],nargs="+",default=[])
    p.add_argument("--plan",choices=["all","priority","five","seven","eight","supplement"])
    args=p.parse_args()
    plan=groups()
    packed=packages(plan)
    owners={g:p for p,gs in packed.items() for g in gs}
    if args.plan:
        for module in dict.fromkeys(owners[g] for g in selected(plan,args.plan)):
            for m in packed[module]:
                for i in plan[m]:
                    if i in STANDALONE:
                        print(STANDALONE[i])
            if any(i in SIGNED_FALLBACKS and i not in PROVED for m in packed[module] for i in plan[m]):
                print(module+"Data")
            print(module)
        sys.exit(0)
    missed=set(SIGNED_FALLBACKS)
    standalones=set(STANDALONE.values())
    for i,name in STANDALONE.items():
        if args.ready or name in args.name:
            write_standalone(i)
    targets=packed if args.ready else dict.fromkeys(owners.get(n,n).removesuffix("Data")
                                                    for n in args.name if n not in standalones)
    for name in targets:
        members=packed[name]
        if write_package(name,members,plan,missed):
            print(name,sum(len(plan[g]) for g in members),flush=True)
    for mode in args.aggregate:
        aggregate(plan,mode)
