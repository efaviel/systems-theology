"""Generate the checked embeddings for the shared seven-block positive family."""
import gzip
import json
from pathlib import Path

HERE=Path(__file__).resolve().parent


def formatted(xs,hexadecimal=False):
    fmt=hex if hexadecimal else str
    return "[\n    "+",\n    ".join(",".join(map(fmt,xs[i:i+12])) for i in range(0,len(xs),12))+"]"


def bundle(k):
    return json.loads(gzip.decompress((HERE/f"Anchors{k}.json.gz").read_bytes()))


def make():
    local={}
    for size in (13,14):
        r=bundle(size)["records"][0]
        if not local:
            family=r["family"]
        assert r["family"]==family
        pairs=sorted(r["maps"])
        rows=[i for i,_ in pairs]
        assert len(set(rows))==len(rows)==(538 if size==13 else 100)
        codes=[]
        for _,p in pairs:
            inv=[p.index(j) for j in range(9)]
            codes.append(sum(v<<(4*j) for j,v in enumerate(inv)))
        local[size]=(rows,codes)
    out="""import FCAnchors.Reduction
import FCNineCover.Data13
import FCNineCover.Data14

/-! Images of the shared seven-block source in one-based catalogue numbering. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCNineCover
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxRecDepth 65536
set_option maxHeartbeats 0

def leadingSource : List ℕ := FAMILY
""".replace("FAMILY","["+",".join(map(str,family))+"]")
    for size,(rows,codes) in local.items():
        out+=f"""
def leading{size}Ids : List ℕ := {formatted(rows)}

private def leading{size}Codes : List ℕ := {formatted(codes,True)}

def leading{size}Rows : List (List ℕ) := leading{size}Ids.map fun i => keep{size}[i-1]!

private theorem leading{size}_checked :
    checkRows #[leadingSource] [] leading{size}Rows leading{size}Codes = true := by decide +kernel

theorem leading{size}_covered (positive : ¬HasDeficientExtension (maskFamily 9 leadingSource))
    (i : ℕ) (hi : i ∈ leading{size}Ids) :
    ¬HasDeficientExtension (maskFamily 9 (keep{size}[i-1]!)) := by
  apply reduce_checked leading{size}_checked _ _ (List.mem_map_of_mem hi) (by simp)
  intro f hf
  have he : f = leadingSource := by simpa using hf
  simpa [he] using positive

theorem leading{size}_id_count : leading{size}Ids.length = {len(rows)} ∧ leading{size}Ids.Nodup := by
  decide +kernel
"""
    out+="\nend ThreeProblems.FCAnchors\n"
    (HERE/"LeadingImages.lean").write_text(out,encoding="utf-8")


if __name__=="__main__":
    make()
