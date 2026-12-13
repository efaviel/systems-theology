import FCSearch.IndexPool

namespace ThreeProblems.FCSearch.Augment

open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

/-- Choose one pool index for every incident triple. Distinct triples have
distinct indices even if the supplied pool repeats an entry. -/
theorem exact_indices {n : Nat} (pool : Array Nat)
    (full : ∀ t : Finset (Fin n), t.card = 3 →
      ∃ i < pool.size, maskSet (n+1) (vertex pool i) = markedBlock t)
    {T : Family (Fin n)} (uniform : ∀ t ∈ T, t.card = 3) :
    ∃ s : List Nat, s.Sublist (List.range pool.size) ∧ s.length = T.card ∧
      maskFamily (n+1) (s.map (vertex pool)) = T.image markedBlock := by
  classical
  let f (t : T) := (full t.val (uniform t.val t.property)).choose
  have spec (t : T) : f t < pool.size ∧ maskSet (n+1) (vertex pool (f t)) = markedBlock t.val :=
    (full t.val (uniform t.val t.property)).choose_spec
  have inj : Function.Injective f := by
    intro a b he
    apply Subtype.ext
    apply marked_injective n
    rw [← (spec a).2, ← (spec b).2,he]
  let chosen := T.attach.image f
  let s := (List.range pool.size).filter (fun i => decide (i ∈ chosen))
  have mem (i : Nat) : i ∈ s ↔ i ∈ chosen := by
    simp only [s,List.mem_filter,List.mem_range,decide_eq_true_eq,and_iff_right_iff_imp]
    intro h
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp h
    exact (spec t).1
  have setEq : s.toFinset = chosen := by ext i; simpa using mem i
  have ndup : s.Nodup := List.nodup_range.filter _
  refine ⟨s,List.filter_sublist,?_,?_⟩
  · rw [← List.toFinset_card_of_nodup ndup,setEq,Finset.card_image_of_injective _ inj,
      Finset.card_attach]
  · ext g
    simp only [mem_maskFamily,List.mem_map,Finset.mem_image]
    constructor
    · rintro ⟨_,⟨i,hi,rfl⟩,rfl⟩
      obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp ((mem i).mp hi)
      exact ⟨t.val,t.property,(spec t).2.symm⟩
    · rintro ⟨t,ht,rfl⟩
      let a : T := ⟨t,ht⟩
      exact ⟨_,⟨f a,(mem _).mpr (Finset.mem_image_of_mem f (Finset.mem_attach _ a)),rfl⟩,
        (spec a).2⟩

theorem exact_restore {n : Nat} {base : List Nat} (valid : ∀ a ∈ base, a < 2^n)
    {pool : Array Nat} {s : List Nat} {T : Family (Fin n)}
    (tails : maskFamily (n+1) (s.map (vertex pool)) = T.image markedBlock) :
    restore (maskFamily n base) T = maskFamily (n+1) (base ++ s.map (vertex pool)) := by
  have old : (maskFamily n base).image oldBlock = maskFamily (n+1) base := by
    ext t
    constructor
    · intro ht
      obtain ⟨a,ha,rfl⟩ := Finset.mem_image.mp ht
      obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp ha
      exact mem_maskFamily.mpr ⟨b,hb,(old_mask (valid b hb)).symm⟩
    · intro ht
      obtain ⟨b,hb,rfl⟩ := mem_maskFamily.mp ht
      exact Finset.mem_image.mpr ⟨_,mem_maskFamily.mpr ⟨b,hb,rfl⟩,old_mask (valid b hb)⟩
  rw [restore, old, ← tails]
  simp [maskFamily, Finset.image_union]

/-- The numerical degree may only increase when a block list repeats an entry. -/
theorem degree_list_le {n : Nat} (rows : List Nat) (j : Fin n) :
    vertexDegree (maskFamily n rows) j ≤ (rows.filter (fun a => a.testBit j.val)).length := by
  have eq : (maskFamily n rows).filter (j ∈ ·) = maskFamily n (rows.filter (fun a => a.testBit j.val)) := by
    ext s
    simp only [Finset.mem_filter,mem_maskFamily,List.mem_filter]
    constructor
    · rintro ⟨⟨a,ha,rfl⟩,hj⟩
      exact ⟨a,⟨ha,mem_maskSet.mp hj⟩,rfl⟩
    · rintro ⟨a,⟨ha,hj⟩,rfl⟩
      exact ⟨⟨a,ha,rfl⟩,mem_maskSet.mpr hj⟩
  unfold vertexDegree
  rw [eq]
  exact Finset.card_image_le.trans (List.toFinset_card_le _)

end ThreeProblems.FCSearch.Augment


