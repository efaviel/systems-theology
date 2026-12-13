import FCNineCover.Degrees
import Mathlib.Data.List.FinRange

/-! Enumerate the point images allowed by individual vertex degrees. -/

namespace ThreeProblems.FCCorePerm

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual ThreeProblems.FCNineCover

def rowDegree (a : List Nat) (i : Nat) : Nat :=
  (a.map fun x => if x.testBit i then 1 else 0).sum

def colors (a : List Nat) : List Nat := List.ofFn fun i : Fin 7 => rowDegree a i.val

theorem colors_of_iso {a b : List Nat} (ga : Good 7 a) (gb : Good 7 b)
    (p : Equiv.Perm (Fin 7)) (h : rename p (unpack 7 a) = unpack 7 b) :
    colors a = (List.ofFn fun i : Fin 7 => (p i).val).map (rowDegree b) := by
  have d (f : List Nat) (gf : Good 7 f) (i : Fin 7) :
      rowDegree f i.val = ∑ s ∈ unpack 7 f, if i ∈ s then 1 else 0 := by
    simpa [rowDegree] using (sum_masks f gf (fun s => if i∈s then 1 else 0))
  rw [colors,List.map_ofFn]
  apply congrArg List.ofFn
  funext i
  change rowDegree a i.val = rowDegree b (p i).val
  rw [d _ ga,d _ gb,←h]
  have hm (s : Finset (Fin 7)) : p i ∈ p.finsetCongr s ↔ i ∈ s := by simp
  simp only [rename,Finset.sum_map,Equiv.coe_toEmbedding,hm]

/-- The rank follows the lexicographic order on all permutations, before filtering by degree. -/
def walk (color : Nat → Nat) : List Nat → List Nat → Nat → (List Nat → Nat → Bool) → Bool
  | [], _, r, test => test [] r
  | d::ds, avail, r, test =>
    avail.all fun x => if d = color x then
      walk color ds (avail.erase x) (r*avail.length+avail.idxOf x) (fun rest t => test (x::rest) t)
    else true

theorem walk_sound (color : Nat → Nat) (xs avail : List Nat) (r : Nat)
    (test : List Nat → Nat → Bool) (perm : xs.Perm avail)
    (ok : walk color (xs.map color) avail r test) : ∃ t, test xs t := by
  induction xs generalizing avail r test with
  | nil => exact ⟨r,ok⟩
  | cons x xs ih =>
    have hx : x ∈ avail := perm.mem_iff.mp (by simp)
    have rest : xs.Perm (avail.erase x) := (List.perm_cons x).mp (perm.trans (List.perm_cons_erase hx))
    have step := List.all_eq_true.mp ok x hx
    simp only at step
    exact ih _ _ _ rest step

def atRank (group : Array Nat) (w rank : Nat) : Bool :=
  if group.size=5040 then group[rank]? == some w else group.contains w

theorem atRank_mem {group : Array Nat} {w rank : Nat} (h : atRank group w rank) : w∈group := by
  unfold atRank at h
  split at h
  · exact Array.mem_of_getElem? (eq_of_beq h)
  · simpa using h

end ThreeProblems.FCCorePerm
