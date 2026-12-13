"""Render a strict LRAT certificate for one marked eight-point base."""
from pathlib import Path
import argparse
import json

from SmallCases import write_when_changed

ROOT=Path(__file__).resolve().parent
WORK=ROOT/".build"


def array(xs):
    return "#["+",".join(map(str,xs))+"]"


def natlist(xs):
    return "["+",".join(map(str,xs))+"]"


def emit(k,b):
    path=WORK/"direct12"/f"{k}-{b:03d}.json"
    record=json.loads(path.read_text())
    d, positions=record["d"],record["base_ids"]
    entries=record["witnesses"]
    name=f"TwelveSat{k}_{b:03d}"
    source=["import FCExact.TwelveSATData", "namespace ThreeProblems.FCExact.Twelve."+name,
            "open ThreeProblems.FCExact.CardSAT Std.Tactic.BVDecide",
            "set_option maxRecDepth 200000","set_option maxHeartbeats 0",
            "def positions : List Nat := "+natlist(positions),
            "def keys : List Nat := "+natlist(u for u,w in entries)]
    clauses=[]
    for idx,(lits,hints) in enumerate(record["steps"],len(positions)+len(entries)+1):
        if lits:
            clauses.append(f".addRup {idx} {array(lits)} {array(hints)}")
        else:
            clauses.append(f".addEmpty {idx} {array(hints)}")
    source.append("def trace : Array LRAT.IntAction := #[\n  "+",\n  ".join(clauses)+"]")
    # The original catalogue order is lexicographic within each block count.
    bases=sorted(list(map(int,l.split()[1:]))for l in (WORK/"n7.txt").read_text().splitlines()
                 if int(l.split()[0])==k)
    base=natlist(bases[b])
    source.extend([f"def base : List Nat := {base}",
                   f"theorem checked : LRAT.check trace (cnf (raw test (lower {d} base) positions keys)) = true := by decide +kernel",
                   "#print axioms checked","end ThreeProblems.FCExact.Twelve."+name])
    write_when_changed(ROOT/(name+".lean"),"\n\n".join(source)+"\n")


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("k",type=int)
    parser.add_argument("index",type=int)
    args=parser.parse_args()
    emit(args.k,args.index)

