"""Produce independent kernel replay units for the thirteen ten-block bases."""

from pathlib import Path
import sys

from EmitPacked import emit
from Generate import HERE


def write_ten(cert, dest):
    groups = {"TripleA":[0,1,2], "TripleB":[3], "TripleC":[4,5,6], "TripleD":[7,8,9,11,12]}
    staging = HERE/".build"/"parts"
    staging.mkdir(exist_ok=True,parents=True)
    for name, indices in groups.items():
        chunks=[]
        for i in indices:
            part=staging/f"ten{i}.lean"
            emit(cert,i,part)
            s=part.read_text(encoding="utf-8")
            chunks.append("/-!"+s.split("/-!",1)[1])
        (dest/f"{name}.lean").write_text(
            "import FCNineCover.MoveSources\nimport FCNineCover.NineMoves\n\n"+"\n".join(chunks),
            encoding="utf-8",newline="\n")
    s="\n".join("import FCNineCover."+name for name in ["DegreeThree",*groups])
    s+="""

/-! # Ten-block bases extended to thirteen blocks on nine points -/

namespace ThreeProblems.FCNineCover

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact

private def tenBases : List (List Nat) := ["""
    s+=", ".join(f"Base10Row{i}.base" for i in range(13))+"]\n"
    s+="""
private theorem present : Eight.keep10.toList.all (fun r => decide (r∈tenBases)) := by
  decide +kernel

theorem ten_base_rows (red7 : ∀ r ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 r))
    (red8 : ∀ r ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 r))
    (supp : ∀ r ∈ FCBulk.supplement, ¬HasDeficientExtension (unpack 8 r)) :
    ∀ B ∈ Eight.keep10.toList, Augment13 B 3 keep13.toList := by
  intro B hb
  have loc : B ∈ tenBases := of_decide_eq_true (List.all_eq_true.mp present B hb)
  simp only [tenBases,List.mem_cons,List.mem_nil_iff,or_false] at loc
  rcases loc with """+" | ".join(["rfl"]*13)+"\n"
    s+="".join(f"  · exact Base10Row{i}.checked red7 red8 supp\n" for i in range(13))
    s+="\n#print axioms ten_base_rows\n\nend ThreeProblems.FCNineCover\n"
    (dest/"TenBase.lean").write_text(s,encoding="utf-8",newline="\n")


if __name__ == "__main__":
    write_ten(Path(sys.argv[1]),HERE)
