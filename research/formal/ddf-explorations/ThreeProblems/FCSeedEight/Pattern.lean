import FCExact.EightData
import FCExact.SevenData
import FCExact.Consequences
import FCSearch.IndexPool

/-! # A certified embedded pattern inside an eight-point augmentation -/

namespace ThreeProblems.FCSeedEight

open ThreeProblems.FCExact
open ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxRecDepth 65536
set_option maxHeartbeats 5000000

def pool : Array Nat := #[135,139,141,142,147,149,150,153,154,156,163,165,166,169,170,172,177,178,180,184,195,197,198,201,202,204,209,210,212,216,225,226,228,232,240]

theorem pool_full (t : Finset (Fin 7)) (h : t.card = 3) :
    ∃ i < pool.size, maskSet 8 (vertex pool i) = markedBlock t := by
  obtain ⟨a,rfl⟩ := (maskSet_bijective 7).surjective t
  exact (show ∀ a : Fin 128, (maskSet 7 a.val).card = 3 →
    ∃ i : Fin pool.size, maskSet 8 (vertex pool i.val) = markedBlock (maskSet 7 a.val)
    from by decide +kernel) a h |>.elim (fun i hi => ⟨i.val,i.isLt,hi⟩)

private def inverseIndex : Array Nat := #[0,0,0,0,0,0,0,0,0,0,0,1,0,2,3,0,0,0,0,4,0,5,6,0,0,7,8,0,9,0,0,0,0,0,0,10,0,11,12,0,0,13,14,0,15,0,0,0,0,16,17,0,18,0,0,0,19,0,0,0,0,0,0,0,0,0,0,20,0,21,22,0,0,23,24,0,25,0,0,0,0,26,27,0,28,0,0,0,29,0,0,0,0,0,0,0,0,30,31,0,32,0,0,0,33,0,0,0,0,0,0,0,34,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0]

def hasBlock (base : List Nat) (u b : Nat) : Bool :=
  let i := (inverseIndex[b-128]?).getD 0
  base.contains b || (decide (vertex pool i = b) && u.testBit i)

abbrev Bad7 := ∀ row ∈ Seven.positive, ¬HasDeficientExtension (unpack 7 row)
abbrev Bad8 := ∀ row ∈ Eight.positive, ¬HasDeficientExtension (unpack 8 row)

private theorem small7 : ∀ row ∈ Seven.positive, ∀ a ∈ row, a < 2^7 := by
  have chk : Seven.positive.toList.all (fun row => row.all (fun a => decide (a < 2^7))) := by
    decide +kernel
  intro row hr a ha
  exact of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp chk row (by simpa using hr)) a ha)

private theorem keep_size : ∀ row ∈ Eight.keep9, (unpack 8 row).card = 9 := by
  have chk : Eight.keep9.toList.all (fun row => decide ((unpack 8 row).card = 9)) := by
    decide +kernel
  intro row hr
  exact of_decide_eq_true (List.all_eq_true.mp chk row (by simpa using hr))

def hit (base : List Nat) (u p : Nat) (target : List Nat) : Bool :=
  target.all (fun a => hasBlock base u (pull p a 8))

def accepts (base : List Nat) (u w : Nat) : Bool :=
  let p := w >>> 12
  let i := (w >>> 2) % 1024
  valid 8 p &&
    if w % 4 = 0 then Seven.positive[i]?.any (hit base u p)
    else if w % 4 = 1 then Eight.positive[i]?.any (hit base u p)
    else Eight.keep9[i]?.any (hit base u p)

private theorem hit_subset {base : List Nat} {u p : Nat} {target : List Nat}
    (H : Family (Fin 8)) (hv : valid 8 p) (hh : hit base u p target)
    (old : ∀ b ∈ base, maskSet 8 b ∈ H)
    (marks : ∀ i : Nat, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H) :
    unpack 8 target ⊆ rename (permutation hv) H := by
  intro b hb
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hb
  have hs : ∀ z ∈ target, hasBlock base u (pull p z 8) = true := by
    simpa [hit,List.all_eq_true] using hh
  refine Finset.mem_map.mpr ⟨maskSet 8 (pull p a 8),?_,image_pull hv a⟩
  rcases Bool.or_eq_true_iff.mp (hs a ha) with h | h
  · exact old _ (by simpa using h)
  · obtain ⟨he,hi⟩ := Bool.and_eq_true_iff.mp h
    have ee : vertex pool ((inverseIndex[pull p a 8-128]?).getD 0) = pull p a 8 := of_decide_eq_true he
    rw [← ee]
    exact marks _ hi

private theorem opt_some {α : Type} {x : Option α} {f : α → Bool} (h : x.any f) :
    ∃ a, x = some a ∧ f a := by cases x with
  | none => simp at h
  | some a => exact ⟨a,rfl,h⟩

theorem accepts_sound {base : List Nat} {u w : Nat} (b7 : Bad7) (b8 : Bad8)
    (H : Family (Fin 8)) (size : H.card = 9) (bad : HasDeficientExtension H)
    (old : ∀ b ∈ base, maskSet 8 b ∈ H)
    (marks : ∀ i : Nat, u.testBit i = true → maskSet 8 (vertex pool i) ∈ H)
    (hw : accepts base u w) : Covered H Eight.keep9.toList := by
  let p := w >>> 12
  let i := (w >>> 2) % 1024
  obtain ⟨hv,hw⟩ := Bool.and_eq_true_iff.mp hw
  change valid 8 p = true at hv
  change (if w % 4 = 0 then Seven.positive[i]?.any (hit base u p)
    else if w % 4 = 1 then Eight.positive[i]?.any (hit base u p)
    else Eight.keep9[i]?.any (hit base u p)) = true at hw
  by_cases h0 : w % 4 = 0
  · rw [ite_eq_left h0] at hw
    obtain ⟨r,hr,hit'⟩ := opt_some hw
    have m := Array.mem_of_getElem? hr
    exact False.elim ((lift_positive (small7 r m) (b7 r m))
      (deficient_subset (hit_subset H hv hit' old marks) (deficient_rename (permutation hv) bad)))
  · rw [ite_eq_right h0] at hw
    by_cases h1 : w % 4 = 1
    · rw [ite_eq_left h1] at hw
      obtain ⟨r,hr,hit'⟩ := opt_some hw
      have m := Array.mem_of_getElem? hr
      exact False.elim (b8 r m
        (deficient_subset (hit_subset H hv hit' old marks) (deficient_rename (permutation hv) bad)))
    · rw [ite_eq_right h1] at hw
      obtain ⟨r,hr,hit'⟩ := opt_some hw
      have m := Array.mem_of_getElem? hr
      refine ⟨r,by simpa using m,permutation hv,Eq.symm ?_⟩
      exact Finset.eq_of_subset_of_card_le (hit_subset H hv hit' old marks)
        (by rw [rename,Finset.card_map,size,keep_size r m])

end ThreeProblems.FCSeedEight
