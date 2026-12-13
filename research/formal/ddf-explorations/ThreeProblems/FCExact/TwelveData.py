"""Render positive embeddings for the direct eight-point twelve-block search."""
from pathlib import Path

from SmallCases import write_when_changed

ROOT=Path(__file__).resolve().parent
WORK=ROOT/".build"
SOURCES=[42,129,278,293,306,406,480,590,607,936,938]


def emit():
    rows=[list(map(int,line.split()[1:])) for line in (WORK/"sole7-old8-12.txt").read_text().splitlines()]
    marks=[list(map(int,line.split())) for line in (WORK/"sole7-map12.txt").read_text().splitlines()]
    if len(rows)!=100 or [i for i,j,p in marks]!=list(range(100)):
        raise ValueError("The direct search requires 100 ordered residual families")
    out=["import FCExact.WeakPositive", "namespace ThreeProblems.FCExact.Twelve",
         "open ThreeProblems.FCExact.Weak ThreeProblems.FCExact.Catalogue",
         "open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny",
         "set_option maxRecDepth 65536", "set_option maxHeartbeats 0",
         "def indices : List Nat := "+str(SOURCES).replace(" ",""),
         "def hits : List Hit := [\n  "+",\n  ".join(
             f"⟨{str(rows[i]).replace(' ','')},{j},{p}⟩" for i,j,p in marks)+"]",
         "def residual : List (List Nat) := hits.map Hit.source",
         "theorem positive (good : Selected indices) : ∀ r∈residual, ¬HasDeficientExtension (unpack 8 r) :=\n"
         "  eight_hits good (by decide +kernel)", "#print axioms positive", "end ThreeProblems.FCExact.Twelve"]
    write_when_changed(ROOT/"TwelveData.lean","\n\n".join(out)+"\n")


if __name__=="__main__":
    emit()

