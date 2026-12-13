import FCPositive.PairModel

namespace FCPositive.Paired

open ThreeProblems.FCSearch ThreeProblems.FCSearch.Augment ThreeProblems.FCExact.Catalogue
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

set_option maxHeartbeats 1500000

theorem checkPair_sound {a b : Mark} (va : Genuine a) (vb : Genuine b)
    (e : Equiv.Perm Point) (le : a.degree ≤ b.degree) (small : a.count ≤ b.degree)
    (eq : a.degree+a.count = b.degree+b.count)
    (iso : rename e (maskFamily 8 b.core) = maskFamily 8 a.core)
    (ok : checkPair a b = true) :
    ∃ o ∈ a.options, o.degree = b.degree ∧
      maskFamily 10 (side a o).extra =
        ((incident b.marker (actual b)).map e.finsetCongr.toEmbedding).image
          (fun s : Finset Point => markedBlock (s.map a.marker.succAboveEmb)) := by
  have tags (i : Point) : lookup b.colors i = lookup a.colors (e i) := by
    rw [va.color_eq,vb.color_eq,←iso,color_map]
  have same : a.stamp = b.stamp := by
    rw [va.stamp_eq,vb.stamp_eq]
    symm
    apply Fintype.sum_equiv e
    intro i
    rw [tags]
  have allp : ∀ p ∈ candidates a.colors b.colors (List.finRange 8), checkOne a b p = true := by
    simpa [checkPair,not_lt_of_ge le,not_lt_of_ge small,eq,same,List.all_eq_true] using ok
  have inc := candidates_complete a.colors b.colors e.symm
    (fun i => by simpa using (tags (e.symm i)).symm) (List.nodup_finRange 8)
  have branch := allp (forPerm e) inc
  have allCore : ∀ c ∈ b.core, (word a.core).testBit (rawPull (forPerm e) c) = true := by
    intro c hc
    apply (word_bit _ _).mpr
    have h₁ : maskSet 8 (rawPull (forPerm e) c) ∈ maskFamily 8 a.core := by
      rw [←iso,←renamed_rows]
      exact mem_maskFamily.mpr ⟨_,List.mem_map.mpr ⟨c,hc,rfl⟩,rfl⟩
    obtain ⟨u,hu,he⟩ := mem_maskFamily.mp h₁
    have bound : rawPull (forPerm e) c < 2^8 := ThreeProblems.FCStructure.pack_lt _ 8
    let first : Fin (2^8) := ⟨u,va.bounded u hu⟩
    let last : Fin (2^8) := ⟨rawPull (forPerm e) c,bound⟩
    have injective : Function.Injective (fun z : Fin (2^8) => maskSet 8 z.val) :=
      (maskSet_bijective 8).injective
    have ident : first = last := @injective first last he
    have hval : u = rawPull (forPerm e) c := congrArg Fin.val ident
    exact hval ▸ hu
  obtain ⟨o,ho,degree,bits⟩ : ∃ o ∈ a.options,
      o.degree = b.degree ∧ o.bits = word (b.tail.map (rawPull (forPerm e))) := by
    have checkedCore : (b.core.all fun c => (word a.core).testBit (rawPull (forPerm e) c)) = true :=
      List.all_eq_true.mpr allCore
    unfold checkOne at branch
    rw [checkedCore] at branch
    simpa [List.any_eq_true] using branch
  have he : maskFamily 8 o.blocks = rename e (maskFamily 8 b.tail) := by
    rw [←renamed_rows]
    exact eq_of_word ((va.options o ho).1.symm.trans bits)
  exact ⟨o,ho,degree,by
    change maskFamily 10 (o.blocks.map (expand a.marker)) = _
    rw [expand_rows _ _ (va.options o ho).2,he,vb.tail]
    rfl⟩

end FCPositive.Paired
