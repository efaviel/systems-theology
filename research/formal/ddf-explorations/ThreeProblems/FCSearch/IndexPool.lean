import FCDual.Masks
import FCSearch.Augment

namespace ThreeProblems.FCSearch.Augment

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCDual

theorem old_mask {n b : Nat} (hb : b < 2^n) : oldBlock (maskSet n b) = maskSet (n+1) b := by
  ext i
  induction i using Fin.lastCases with
  | last => simp [oldBlock, Fin.castSucc_ne_last, Nat.testBit_lt_two_pow hb]
  | cast i => simp [oldBlock]

theorem marked_injective (n : Nat) : Function.Injective (@markedBlock n) := by
  intro s t he
  ext i
  have h := congrArg (fun a : Finset (Fin (n+1)) => i.castSucc ∈ a) he
  simpa [markedBlock, oldBlock] using h

/-- Mask at the specified index. Out-of-range indices use zero. -/
abbrev vertex (pool : Array Nat) (i : Nat) : Nat := (pool[i]?).getD 0

theorem marked_mask {n b : Nat} (hb : b < 2^n) :
    markedBlock (maskSet n b) = maskSet (n+1) (2^n ||| b) := by
  have singleton : maskSet (n+1) (2^n) = {Fin.last n} := by
    ext i
    simp only [mem_maskSet, Nat.testBit_two_pow, decide_eq_true_eq, Finset.mem_singleton]
    constructor
    · intro he
      exact Fin.ext he.symm
    · rintro rfl
      rfl
  simp [markedBlock, old_mask hb, maskSet_or, singleton]

/-- For concrete pools this condition tests only masks and ordinary array
membership. The abstract statement also covers each triple as a finset. -/
theorem full_of_masks {n : Nat} {pool : Array Nat}
    (full : ∀ a : Fin (2^n), (maskSet n a.val).card = 3 → (2^n ||| a.val) ∈ pool) :
    ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t := by
  intro t ht
  obtain ⟨a,rfl⟩ := (maskSet_bijective n).surjective t
  obtain ⟨i,hi,he⟩ := Array.mem_iff_getElem.mp (full a ht)
  exact ⟨i,hi,by simp [vertex,hi,he,marked_mask a.isLt]⟩

/-- A covered triple family supplies an increasing sublist of indices of the
specified size, each of which names a block of the normalized family. -/
theorem choose_indices {n : Nat} (pool : Array Nat)
    (full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    {B T : Family (Fin n)} (uniform : ∀ t ∈ T, t.card = 3) :
    ∃ s : List Nat, s.Sublist (List.range pool.size) ∧ s.length = T.card ∧
      ∀ i ∈ s, maskSet (n+1) (vertex pool i) ∈ restore B T := by
  let H := restore B T
  let good := (List.range pool.size).filter fun i => decide (maskSet (n+1) (vertex pool i) ∈ H)
  have enough : T.card ≤ good.length := by
    have sub : T.image markedBlock ⊆ good.toFinset.image (fun i => maskSet (n+1) (vertex pool i)) := by
      intro b hb
      obtain ⟨t,ht,rfl⟩ := Finset.mem_image.mp hb
      obtain ⟨i,hi,he⟩ := full t (uniform t ht)
      apply Finset.mem_image.mpr ⟨i,_,he⟩
      simp only [List.mem_toFinset, good, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨hi,he ▸ Finset.mem_union_right _ (Finset.mem_image_of_mem _ ht)⟩
    calc
      T.card = (T.image markedBlock).card := (Finset.card_image_of_injective _ (marked_injective n)).symm
      _ ≤ _ := Finset.card_le_card sub
      _ ≤ good.toFinset.card := Finset.card_image_le
      _ ≤ good.length := List.toFinset_card_le _
  refine ⟨good.take T.card,(List.take_sublist _ _).trans List.filter_sublist,by simp [enough],?_⟩
  intro i hi
  have hgood := (List.take_sublist T.card good).subset hi
  exact of_decide_eq_true (List.mem_filter.mp hgood).2

theorem old_in_restore {n : Nat} {base : List Nat} (valid : ∀ a ∈ base, a < 2^n)
    (T : Family (Fin n)) {a : Nat} (ha : a ∈ base) :
    maskSet (n+1) a ∈ restore (maskFamily n base) T := by
  apply Finset.mem_union_left
  exact Finset.mem_image.mpr ⟨maskSet n a,mem_maskFamily.mpr ⟨a,ha,rfl⟩,old_mask (valid a ha)⟩

end ThreeProblems.FCSearch.Augment




