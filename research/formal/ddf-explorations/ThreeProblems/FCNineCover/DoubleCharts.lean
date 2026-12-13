import FCNineCover.Marked
import FCSearch.IndexPool

/-! # Certified marked charts for a pair of nine-point vertex deletions -/

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCSearch.Augment ThreeProblems.FCDual

def restoreList (n : Nat) (C Y : List Nat) : List Nat := C ++ Y.map (fun a => 2^n ||| a)

theorem unpack_restoreList {n : Nat} (C Y : List Nat)
    (hc : ∀ a∈C, a<2^n) (hy : ∀ a∈Y, a<2^n) :
    unpack (n+1) (restoreList n C Y) = restore (unpack n C) (unpack n Y) := by
  ext a
  constructor
  · intro h
    obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp h
    rcases List.mem_append.mp hb with h | h
    · exact Finset.mem_union_left _ (Finset.mem_image.mpr
        ⟨_,mem_maskFamily.mpr ⟨_,h,rfl⟩,old_mask (hc _ h)⟩)
    · obtain ⟨c,hc',rfl⟩ := List.mem_map.mp h
      exact Finset.mem_union_right _ (Finset.mem_image.mpr
        ⟨_,mem_maskFamily.mpr ⟨_,hc',rfl⟩,marked_mask (hy _ hc')⟩)
  · intro h
    rcases Finset.mem_union.mp h with h | h
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp hs
      exact mem_maskFamily.mpr ⟨_,List.mem_append_left _ hb,(old_mask (hc _ hb)).symm⟩
    · obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp hs
      exact mem_maskFamily.mpr ⟨_,List.mem_append_right _ (List.mem_map.mpr ⟨_,hb,rfl⟩),
        (marked_mask (hy _ hb)).symm⟩

structure Mark where
  core : Nat
  marked : List Nat
deriving Inhabited

def Mark.blocks (m : Mark) (cores : Array (List Nat)) : List Nat := cores[m.core]?.getD []

def markCheck (cores : Array (List Nat)) (marks : Array Mark) (row : List Nat) (y w : Nat) : Bool :=
  let p:=w/1024
  (marks[w%1024]?).any fun m =>
    let C:=m.blocks cores
    C.all (fun a => decide (a<128)) && m.marked.all (fun a => decide (a<128)) &&
      valid 8 p && decide (point p y=7) && matchesRow 8 p row (restoreList 7 C m.marked) true

theorem markCheck_sound {cores : Array (List Nat)} {marks : Array Mark}
    {C Y : Family (Fin 7)} {row : List Nat} (e : Equiv.Perm (Fin 8))
    (hr : rename e (restore C Y) = unpack 8 row) {w : Nat}
    (ok : markCheck cores marks row (e (Fin.last 7)).val w) :
    ∃ i : Fin marks.size, ∃ q : Equiv.Perm (Fin 7),
      rename q C = unpack 7 (marks[i].blocks cores) ∧
      rename q Y = unpack 7 marks[i].marked := by
  unfold markCheck at ok
  cases entry : marks[w%1024]? with
  | none => simp [entry] at ok
  | some m =>
    rw [entry] at ok
    obtain ⟨first,hit⟩ := Bool.and_eq_true_iff.mp ok
    obtain ⟨first,point_ok⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨first,hp⟩ := Bool.and_eq_true_iff.mp first
    obtain ⟨hC,hY⟩ := Bool.and_eq_true_iff.mp first
    have fix : (e.trans (permutation hp)) (Fin.last 7) = Fin.last 7 := Fin.ext (of_decide_eq_true point_ok)
    have same := matches_equal hp hit
    have h := chart_certificate (e.trans (permutation hp)) fix (show
        rename (e.trans (permutation hp)) (restore C Y) = restore (unpack 7 (m.blocks cores)) (unpack 7 m.marked) from by
      rw [← rename_trans,hr,same,unpack_restoreList]
      · exact fun a ha => of_decide_eq_true (List.all_eq_true.mp hC a ha)
      · exact fun a ha => of_decide_eq_true (List.all_eq_true.mp hY a ha))
    obtain ⟨bound,rfl⟩ := Array.getElem?_eq_some_iff.mp entry
    exact ⟨⟨_,bound⟩,h⟩

def checkMarks (rows : Array (List Nat)) (cores : Array (List Nat)) (marks : Array Mark)
    (words : Array Nat) : Bool :=
  (List.range rows.size).all fun i => (List.range 8).all fun y =>
    markCheck cores marks (rows[i]?.getD []) y (words[i*8+y]?.getD 0)

theorem charts_of_check {rows cores : Array (List Nat)} {marks : Array Mark} {words : Array Nat}
    (ok : checkMarks rows cores marks words) {C Y : Family (Fin 7)}
    (row : Covered (restore C Y) rows.toList) :
    ∃ i : Fin marks.size, ∃ q : Equiv.Perm (Fin 7),
      rename q C = unpack 7 (marks[i].blocks cores) ∧ rename q Y = unpack 7 marks[i].marked := by
  obtain ⟨r,hr,e,he⟩ := row
  obtain ⟨i,hi,ei⟩ := Array.mem_iff_getElem.mp (Array.mem_toList_iff.mp hr)
  let y:=e (Fin.last 7)
  have test := List.all_eq_true.mp (List.all_eq_true.mp ok i (List.mem_range.mpr hi))
    y.val (List.mem_range.mpr y.isLt)
  apply markCheck_sound e he
  simpa only [Array.getElem?_eq_getElem hi,Option.getD_some,ei] using test

end ThreeProblems.FCNineCover.Double
