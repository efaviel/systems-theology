"""Write and validate the four formal negative witnesses from the exact hole masks."""
from pathlib import Path
import json
from functools import reduce
from operator import and_

HERE=Path(__file__).resolve().parent
rows=json.loads((HERE/"Deficient14.json").read_text())
head="""import FCDual.SingleCoordinate
import FCDual.Masks

/-! Exact deficient witnesses for the four non-FC fourteen-block anchor families. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def tests (g : List ℕ) (extra : List (List ℕ)) (i : Fin 9) : Family (Fin 9) :=
  canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i

private theorem from_tests (g : List ℕ) (extra : List (List ℕ)) (m : List ℕ)
    (h : ∀ j : Fin 9, ∑ i : Fin 9, ((m[i.val]?.getD 0 : ℕ) : ℤ) * frequencyRow (tests g extra i) j < 0) :
    HasDeficientExtension (maskFamily 9 g) := by
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  apply strict_multiplier_excludes_poonen_weight _ _ _ _ h
  intro i
  have ht := stable_canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i
  exact ⟨ht.1, fun b hb a ha => ht.2 b hb a (Finset.mem_union_left _ ha)⟩

"""
def fs(l): return "["+", ".join(map(str,l))+"]"
for row in rows:
    fam=row["family"]
    extra=[None]*9
    mult=[0]*9
    for w,h in row["holes"]:
        holes={s for s in range(512) if int(h,16)>>s&1}
        b=reduce(and_,holes)
        assert b.bit_count()==1
        i=b.bit_length()-1
        included={s for s in range(512) if s&b and s not in holes}
        mins=[s for s in included if not any(t!=s and t&s==t for t in included)]
        extra[i]=sorted(s for s in mins if not any((g&b) and g&s==g for g in fam))
        mult[i]=w
        rec={s for s in range(512) if s&b and not any(g&b and g&s==g for g in [*fam,*extra[i]])}
        assert rec==holes
    k=row["anchor"]
    head+=f"def anchor{k} : List ℕ := {fs(fam)}\n"
    head+=f"private def extra{k} : List (List ℕ) := [{', '.join(fs(s) for s in extra)}]\n"
    head+=f"private def multiplier{k} : List ℕ := {fs(mult)}\n\n"
    head+=f"theorem deficient{k} : HasDeficientExtension (maskFamily 9 anchor{k}) :=\n"
    head+=f"  from_tests anchor{k} extra{k} multiplier{k} (by decide +kernel)\n\n"
head+="\n".join("#print axioms deficient"+str(row["anchor"]) for row in rows)
head+="\n\nend ThreeProblems.FCAnchors\n"
(HERE/"Negative.lean").write_text(head,encoding="utf-8")

