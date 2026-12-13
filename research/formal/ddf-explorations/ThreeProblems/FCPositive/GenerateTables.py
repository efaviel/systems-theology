"""Generate finite capacity, action and target tables for the nine-point proofs."""
from argparse import ArgumentParser
from pathlib import Path
import json

BASE = Path(__file__).resolve().parent
from GenerateTraces import MODES

def packed(xs,width):
    return hex(sum(x << (width * i) for i,x in enumerate(xs)))

def image(s,p):
    return sum(1<<j for i,j in enumerate(p) if (s>>i) & 1)

def generate(i):
    d = json.loads((BASE/".build"/f"nine{i:02d}-{MODES[i]}.json").read_bytes())
    n=d["n"]
    N=2**n
    w=d["weights"]
    q=[sum(v if (s>>j)&1 else -v for j,v in enumerate(w)) for s in range(N)]
    width=max(x.bit_length() for x in q)
    maps = ",\n  ".join(packed((image(s,p) for s in range(N)),n) for p in d["permutations"])
    name=f"Case{i:02d}"
    s=f"""import FCPositive.{name}

/-! Bit-packed tables for the positive certificate on pattern {i}. -/

namespace FCPositive.{name}

open ThreeProblems.FCDual.Residual

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def data : Inputs := ⟨{N},
  fun m => ({packed((max(0,-x) for x in q),width)} >>> ({width}*m)) % {2**width},
  fun m => ({packed((max(0,x) for x in q),width)} >>> ({width}*m)) % {2**width},
  {hex(sum(1<<a for a in d["family"]))}.testBit⟩

def tables : Array Nat := #[
  {maps}]

def action (p s : Nat) := ((tables[p]?.getD 0) >>> ({n}*s)) % {N}

def indexes := List.range {len(d["permutations"])}

def budget : Nat := {sum(max(0,-v) for v in q)}

theorem replayed : treeCheck data action tree {{}} indexes {{}} budget = true := by decide +kernel

end FCPositive.{name}
"""
    if i == 0:
        s = s.replace("import FCPositive.Case00", "import FCPositive.KernelProbe")
        s = s.replace(":= by decide +kernel", ":= KernelProbe.first_tree_replay")
    (BASE/f"Run{i:02d}.lean").write_text(s,encoding="utf-8")
    claim = f"""import FCPositive.Semantic
import FCPositive.Run{i:02d}

namespace FCPositive.{name}

open ThreeProblems.FCDual
open ThreeProblems.FCDual.Residual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 100000
set_option maxHeartbeats 0

def code (p : Nat) := group[p]?.getD 0

theorem positive : ¬ HasDeficientExtension (maskFamily 9 generators) :=
  checkedTables (codes := code) (w := weights) (by decide +kernel) replayed

end FCPositive.{name}
"""
    (BASE/f"Claim{i:02d}.lean").write_text(claim,encoding="utf-8")

if __name__ == "__main__":
    p=ArgumentParser()
    p.add_argument("--row",type=int,nargs="+",default=[0,1])
    for i in p.parse_args().row:
        generate(i)

