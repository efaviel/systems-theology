"""Produce the Lean proofs for the eighteen deficient thirteen-block anchors."""
from pathlib import Path
from functools import reduce
from operator import and_
import json,gzip,sys
HERE=Path(__file__).resolve().parent
sys.dont_write_bytecode=True
sys.path[:0]=[str(HERE.parent/"FCDual"),str(HERE.parent/"FCSearch"/".build")]
from embed9 import contained
rows=json.loads(gzip.decompress((HERE/"Deficient13.json.gz").read_bytes()))
old=[71,75,77,78,401,402,404,408,417,418,420,424,432,464,480]
fmt=lambda v:"["+",".join(map(str,v))+"]"
source="""import FCExact.NineLower
import FCDual.SingleCoordinate

/-! The eighteen deficient thirteen-block anchor families. -/

namespace ThreeProblems.FCAnchors

open ThreeProblems.FCDual
open ThreeProblems.FCExact.Catalogue
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

set_option maxRecDepth 65536
set_option maxHeartbeats 0

private def oldFamily : List ℕ := [71,75,77,78,401,402,404,408,417,418,420,424,432,464,480]

private theorem inside_old (g : List ℕ) (p : ℕ) (hv : valid 9 p)
    (hm : matchesRow 9 p oldFamily g false) : HasDeficientExtension (maskFamily 9 g) :=
  deficient_subset (matches_subset hv hm)
    (deficient_rename (permutation hv) ThreeProblems.FCExact.nine_deficient)

private def anchorTests (g : List ℕ) (extra : List (List ℕ)) (i : Fin 9) : Family (Fin 9) :=
  canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i

private theorem from_anchor_tests (g : List ℕ) (extra : List (List ℕ)) (m : List ℕ)
    (h : ∀ j : Fin 9, ∑ i : Fin 9, ((m[i.val]?.getD 0 : ℕ) : ℤ) * frequencyRow (anchorTests g extra i) j < 0) :
    HasDeficientExtension (maskFamily 9 g) := by
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  apply strict_multiplier_excludes_poonen_weight _ _ _ _ h
  intro i
  have ht := stable_canonical (maskFamily 9 g ∪ maskFamily 9 (extra[i.val]?.getD [])) i
  exact ⟨ht.1, fun b hb a ha => ht.2 b hb a (Finset.mem_union_left _ ha)⟩

"""
for r in rows:
    idx=r["anchor"]
    fam=r["family"]
    source+=f"def bad13row{idx} : List ℕ := {fmt(fam)}\n\n"
    perm=contained(fam,old)
    if perm is not None:
        inv=sum(perm.index(i)<<(4*i) for i in range(9))
        source+=f"theorem bad13_{idx} : HasDeficientExtension (maskFamily 9 bad13row{idx}) :=\n"
        source+=f"  inside_old _ {hex(inv)} (by decide +kernel) (by decide +kernel)\n\n"
    else:
        extra=[None]*9
        weights=[None]*9
        for w,h in r["holes"]:
            B={s for s in range(512) if int(h,16)>>s&1}
            pivot=reduce(and_,B,511)
            assert pivot.bit_count()==1
            j=pivot.bit_length()-1
            included={s for s in range(512) if s&pivot and s not in B}
            cores=[s for s in included if not any(t!=s and s&t==t for t in included)]
            extra[j]=sorted(s for s in cores if not any(g&pivot and s&g==g for g in fam))
            weights[j]=w
            assert B=={s for s in range(512) if s&pivot and not any(s&g==g and g&pivot for g in [*fam,*extra[j]])}
        source+=f"private def aux13_{idx} : List (List ℕ) := [{','.join(fmt(x) for x in extra)}]\n"
        source+=f"theorem bad13_{idx} : HasDeficientExtension (maskFamily 9 bad13row{idx}) :=\n"
        source+=f"  from_anchor_tests _ aux13_{idx} {fmt(weights)} (by decide +kernel)\n\n"
source+="def signed13Rows : List (List ℕ) := [" + ",".join("bad13row"+str(r["anchor"]) for r in rows)+"]\n\n"
source+="theorem signed13_deficient (a : List ℕ) (h : a ∈ signed13Rows) : HasDeficientExtension (maskFamily 9 a) := by\n"
source+="  simp only [signed13Rows, List.mem_cons, List.not_mem_nil, or_false] at h\n"
source+="  rcases h with "+ " | ".join("rfl" for _ in rows)+"\n"
for r in rows:source+=f"  · exact bad13_{r['anchor']}\n"
source+="\n#print axioms signed13_deficient\n\nend ThreeProblems.FCAnchors\n"
(HERE/"NegativeThirteen.lean").write_text(source,encoding="utf-8")

