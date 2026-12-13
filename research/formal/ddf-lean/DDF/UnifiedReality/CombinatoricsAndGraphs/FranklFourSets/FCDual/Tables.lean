import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Certificate

/-! Packed lookup tables are sufficient when they agree on the finitely many
ordinary subset masks. Certificates can supply different representations of
the same prices and permutations. -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets

set_option linter.unusedSimpArgs false

theorem empty_potential (d : Inputs) (B : Nat → Bool) :
    potential d B {} = ∑ i ∈ Finset.range d.N,
      if B i then (d.pos i : Int) else (d.neg i : Int) := by
  simp only [potential, bankSum, Std.TreeMap.getD_emptyc, impCredit, Nat.cast_zero, ite_self,
    Finset.sum_const_zero, add_zero]
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro i _
  cases hv : B i <;> simp [hv,negCredit,posCredit]

theorem forcesOfTables {n : Nat} {A w group : List Nat} {d : Inputs} {act : Nat → Nat → Nat}
    {codes : Nat → Nat} {tr : Tree} {need : Nat}
    (hw : ∃ i < n, 0 < pointWeight w i)
    (size : d.N = 2^n)
    (table : ∀ i : Fin (2^n),
      d.neg i.val = (spec n A w).neg i.val ∧ d.pos i.val = (spec n A w).pos i.val ∧
      d.gen i.val = (spec n A w).gen i.val)
    (good : ∀ p ∈ group, groupOK n A w (codes p) = true)
    (orbitTable : ∀ p ∈ group, ∀ i : Fin (2^n), act p i.val = action n (codes p) i.val)
    (targetOK : need = target d)
    (ok : treeCheck d act tr {} group {} need = true) :
    ¬HasDeficientExtension (maskFamily n A) := by
  have mdl (ctx : Decisions) (x : Test n A) (hx : Fits ctx (member x)) : Model d ctx (member x) := by
    have h := test_model n A w ctx x hx
    refine ⟨?_, ?_, hx.1, hx.2, ?_⟩
    · rw [size]; exact h.source
    · rw [size]; exact h.sink
    · intro a g ha hag ham hmem
      rw [size] at ha hag
      have hg : g < 2^n := lt_of_le_of_lt Nat.right_le_or hag
      rw [(table ⟨g,hg⟩).2.2] at hmem
      exact h.join _ _ ha hag ham hmem
  have sym (p) (hp : p ∈ group) :
      Symmetric d.N (member (n := n) (A := A)) (cost w) {} act p := by
    have h := valid_sym (good p hp)
    rw [size]
    refine ⟨fun i hi => ?_, ?_⟩
    · rw [orbitTable p hp ⟨i,hi⟩]
      exact h.1 i hi
    · intro x hx
      obtain ⟨y,hy,hc,hm⟩ := h.2 x hx
      exact ⟨y,hy,hc,fun i hi => (hm i hi).trans (congrArg (member x) (orbitTable p hp ⟨i,hi⟩).symm)⟩
  have budget (x : Test n A) (_ : Fits {} (member x)) :
      potential d (member x) {} - (need : Int) ≤ cost w x := by
    rw [targetOK, ← initial_cut x, empty_potential, empty_potential]
    unfold target
    rw [size]
    apply le_of_eq
    apply congrArg₂ (· - ·)
    · apply Finset.sum_congr rfl
      intro i hi
      have hb : i < 2^n := Finset.mem_range.mp hi
      rw [(table ⟨i,hb⟩).1,(table ⟨i,hb⟩).2.1]
    · congr 1
      apply Finset.sum_congr rfl
      intro i hi
      exact (table ⟨i,Finset.mem_range.mp hi⟩).1
  have checked := treeCheck_sound mdl sym budget ok
  rw [deficient_extension_iff_strict_separator, ← poonen_nonFC_iff_strict_separator]
  intro impossible
  apply impossible
  obtain ⟨i,hi,hp⟩ := hw
  refine ⟨fun j => (pointWeight w j.val : Real), fun _ => Nat.cast_nonneg _, ?_, ?_⟩
  · refine ⟨⟨i,hi⟩, ?_⟩
    change (0 : Real) < (pointWeight w i : Real)
    exact_mod_cast hp
  · intro B hB
    let x : Test n A := ⟨B,hB⟩
    have h := checked x (root_fits x)
    change 0 ≤ ∑ s ∈ B, FCStructure.share (fun j : Fin n => pointWeight w j.val) s at h
    rw [FCStructure.share_sum] at h
    change (0 : Real) ≤ ∑ j : Fin n, (pointWeight w j.val : Real) * (frequencyRow B j : Real)
    exact_mod_cast h

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Residual
