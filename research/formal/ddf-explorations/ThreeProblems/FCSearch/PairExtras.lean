import FCSearch.PairGeometry
import FCSearch.ExactPool

namespace ThreeProblems.FCSearch.PairGeometry

open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDual
open ThreeProblems.FCSearch.Augment
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

theorem push_pull {n : Nat} (x : Fin (n+1)) (s : Finset (Fin (n+1))) :
    (pullbackSet x s).map x.succAboveEmb = s.erase x := by
  ext v
  by_cases eq : v = x
  · subst v
    simp [Finset.mem_map,Fin.succAbove_ne]
  · obtain ⟨j,rfl⟩ := Fin.exists_succAbove_eq eq
    change x.succAboveEmb j ∈ _ ↔ _
    rw [Finset.mem_map']
    simp [pullbackSet,Fin.succAbove_ne]

theorem recover_absent {n : Nat} (x : Fin (n+1)) (T : Blocks (n+1)) :
    (deleteVertexFamily x T).image (fun v => v.map x.succAboveEmb) = T.filter (x ∉ ·) := by
  ext v
  constructor
  · intro h
    obtain ⟨_,hh,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hh
    rw [push_pull, Finset.erase_eq_of_notMem (Finset.mem_filter.mp hs).2]
    exact hs
  · intro h
    exact Finset.mem_image.mpr ⟨_,Finset.mem_image.mpr ⟨v,h,rfl⟩,
      (push_pull x v).trans (Finset.erase_eq_of_notMem (Finset.mem_filter.mp h).2)⟩

theorem side_formula {H : Blocks 10} {B extra : List Nat} {y b : Fin 9} {e : Equiv.Perm (Fin 8)}
    (inc : rename e (incident b (maskFamily 9 B)) = deleteVertexFamily y (incident (Fin.last 9) H))
    (side : maskFamily 10 extra = (rename e (incident b (maskFamily 9 B))).image
      (fun t => markedBlock (t.map y.succAboveEmb))) :
    maskFamily 10 extra = ((incident (Fin.last 9) H).filter (y ∉ ·)).image markedBlock := by
  rw [side,inc,← recover_absent y (incident (Fin.last 9) H),Finset.image_image]
  rfl

private theorem last_map : (Fin.last 9).succAboveEmb = Fin.castSuccEmb := by
  ext i
  fin_cases i <;> decide

theorem last_reconstruct (H : Blocks 10) :
    H = restore (deleteVertexFamily (Fin.last 9) H) (incident (Fin.last 9) H) := by
  have idL : liftLabels (Fin.last 9) (Equiv.refl (Fin 9)) = Equiv.refl (Fin 10) := by
    ext i
    fin_cases i <;> decide +kernel
  have h := restore_family (Fin.last 9) (Equiv.refl (Fin 9)) H
  rw [idL] at h
  simpa [Equiv.finsetCongr_apply] using h

theorem extra_in_family {H : Blocks 10} {y : Fin 9} {extra : List Nat}
    (side : maskFamily 10 extra = ((incident (Fin.last 9) H).filter (y ∉ ·)).image markedBlock)
    {a : Nat} (ha : a ∈ extra) : maskSet 10 a ∈ H := by
  have h : maskSet 10 a ∈ maskFamily 10 extra := mem_maskFamily.mpr ⟨a,ha,rfl⟩
  rw [side] at h
  obtain ⟨t,ht,eq⟩ := Finset.mem_image.mp h
  rw [← eq,last_reconstruct H]
  exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t,(Finset.mem_filter.mp ht).1,rfl⟩)

theorem avoids_in_extra {H : Blocks 10} {y : Fin 9} {extra : List Nat}
    (side : maskFamily 10 extra = ((incident (Fin.last 9) H).filter (y ∉ ·)).image markedBlock)
    (valid : ∀ a ∈ extra, a < 2^10) {m : Nat} (bound : m < 2^10)
    (mark : m.testBit 9 = true) (away : m.testBit y.val = false)
    (hm : maskSet 10 m ∈ H) : m ∈ extra := by
  let s := maskSet 10 m
  have yes : Fin.last 9 ∈ s := mem_maskSet.mpr mark
  have old : (pullbackSet (Fin.last 9) s).map Fin.castSuccEmb = s.erase (Fin.last 9) := by
    simpa only [← last_map] using push_pull (Fin.last 9) s
  have full : markedBlock (pullbackSet (Fin.last 9) s) = s := by
    simp only [markedBlock,oldBlock,old,Finset.insert_erase yes]
  have absent : y ∉ pullbackSet (Fin.last 9) s := by
    have eq : (Fin.last 9).succAbove y = y.castSucc := by
      change (Fin.last 9).succAboveEmb y = _
      rw [last_map]
      rfl
    simp only [pullbackSet,Finset.mem_filter,Finset.mem_univ,true_and,eq]
    intro h
    have on : m.testBit y.castSucc.val = true := (mem_maskSet (n := 10) (i := y.castSucc) (k := m)).mp h
    exact Bool.false_ne_true (away.symm.trans on)
  have hs : s ∈ maskFamily 10 extra := by
    rw [side]
    exact Finset.mem_image.mpr ⟨_,Finset.mem_filter.mpr
      ⟨Finset.mem_image.mpr ⟨s,Finset.mem_filter.mpr ⟨hm,yes⟩,rfl⟩,absent⟩,full⟩
  obtain ⟨a,ha,eq⟩ := mem_maskFamily.mp hs
  have inj := (maskSet_bijective 10).injective (a₁ := (⟨a,valid a ha⟩ : Fin (2^10)))
    (a₂ := (⟨m,bound⟩ : Fin (2^10))) eq
  have am : a = m := congrArg (fun v : Fin (2^10) => v.val) inj
  simpa only [← am] using ha

end ThreeProblems.FCSearch.PairGeometry
