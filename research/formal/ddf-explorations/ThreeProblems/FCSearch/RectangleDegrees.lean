import FCSearch.RectangleFamily

namespace ThreeProblems.FCSearch.Rectangles

open ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCDual (maskSet mem_maskSet mem_maskFamily)
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

def count (r : List Nat) (i : Nat) := (r.filter (fun a => a.testBit i)).length

theorem degree_bound (r : List Nat) (i : Fin 9) :
    vertexDegree (unpack 9 r) i ≤ count r i.val := by
  have agree : (unpack 9 r).filter (i ∈ ·) = unpack 9 (r.filter (fun a => a.testBit i.val)) := by
    ext b
    constructor
    · intro h
      obtain ⟨old,on⟩ := Finset.mem_filter.mp h
      obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp old
      exact mem_maskFamily.mpr ⟨a,List.mem_filter.mpr ⟨ha,mem_maskSet.mp on⟩,rfl⟩
    · intro h
      obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp h
      obtain ⟨old,on⟩ := List.mem_filter.mp ha
      exact Finset.mem_filter.mpr ⟨mem_maskFamily.mpr ⟨a,old,rfl⟩,mem_maskSet.mpr on⟩
  rw [vertexDegree,agree]
  exact Finset.card_image_le.trans (List.toFinset_card_le _)

def counts (r : List Nat) : Array Nat := (List.range 7).toArray.map (count r)

def compatible (u v : Array Nat) : Bool :=
  (List.range 7).all fun k => decide (5 ≤ vertex u k + vertex v k)

theorem counts_at {r : List Nat} {i : Nat} (h : i < 7) : vertex (counts r) i = count r i := by
  simp [vertex,counts,h]

theorem min_compatible {core : List Nat} {lp rp : Array Nat} {x y : Nat}
    (low : ∀ i : Fin 9, 5 ≤ vertexDegree (unpack 9 (blocks core lp rp x y)) i) :
    compatible (counts (core ++ select lp x)) (counts (select rp y)) := by
  apply List.all_eq_true.mpr
  intro i hi
  have bound := List.mem_range.mp hi
  let j : Fin 9 := ⟨i,by omega⟩
  have enough := (low j).trans (degree_bound (blocks core lp rp x y) j)
  rw [counts_at bound,counts_at bound]
  apply decide_eq_true
  simpa only [count,blocks,List.filter_append,List.length_append,j] using enough

end ThreeProblems.FCSearch.Rectangles
