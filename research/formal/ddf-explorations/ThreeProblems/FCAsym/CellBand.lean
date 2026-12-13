import FCAsym.DensityBand

/-!
# A large independent set among cells containing hot triples

Every pair of ground points occurs in at most one cell. Each point of a
cell enters some block within it, and each cell has a triple with eight
leaves inside. A strict separator forces an independent set of size at
least one fiftieth of the minimum number of cells through a point.
-/

namespace FCAsym
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem cell_independence {n r : ℕ} (npos : 0 < n) {G C : Family (Fin n)}
    (hu : FourUniform G) (hn : PoonenNonFC G)
    (regular : ∀ x, r ≤ (C.filter fun c => x ∈ c).card)
    (linear : ∀ a ∈ C, ∀ b ∈ C, ∀ x ∈ a, ∀ y ∈ a, x ≠ y → x ∈ b → y ∈ b → a = b)
    (span : ∀ c ∈ C, ∀ x ∈ c, ∃ g ∈ G, x ∈ g ∧ g ⊆ c)
    (hot : ∀ c ∈ C, ∃ T ⊆ c, T.card = 3 ∧ 8 ≤ ((leafSet G T) ∩ c).card) :
    ∃ W : Finset (Fin n), r ≤ 50 * W.card ∧ ∀ c ∈ C, ¬c ⊆ W := by
  classical
  obtain ⟨l,lp,h⟩ := singleton_ordering hn
  obtain ⟨x,_,mx⟩ := exists_max_image univ l
    (show (univ : Finset (Fin n)).Nonempty from ⟨⟨0,npos⟩,mem_univ _⟩)
  let S := univ.filter fun y => y ≠ x ∧ l x < 7*l y
  let A := C.filter fun c => x ∈ c
  have select (c : Finset (Fin n)) : ∃ y, c ∈ A → y ∈ S ∧ y ∈ c := by
    by_cases hc : c ∈ A
    · obtain ⟨hC,hx⟩ := mem_filter.mp hc
      obtain ⟨g,hg,hxg,hgc⟩ := span _ hC _ hx
      obtain ⟨y,hy,large⟩ := block_neighbour h hg (hu g hg) hxg
      exact ⟨y,fun _ => ⟨mem_filter.mpr ⟨mem_univ _,(mem_erase.mp hy).1,large⟩,
        hgc (mem_erase.mp hy).2⟩⟩
    · exact ⟨x,fun bad => (hc bad).elim⟩
  choose f hf using select
  have many : A.card ≤ S.card := by
    apply card_le_card_of_injOn f
    · intro c hc
      exact (hf c hc).1
    · intro a ha b hb he
      obtain ⟨haC,hxa⟩ := mem_filter.mp ha
      obtain ⟨hbC,hxb⟩ := mem_filter.mp hb
      exact linear _ haC _ hbC _ hxa _ (hf a ha).2
        (mem_filter.mp (hf a ha).1).2.1.symm hxb (he ▸ (hf b hb).2)
  obtain ⟨W,_,sz,comparable⟩ := find_band (S := S) (lp x) fun y hy =>
    ⟨(mem_filter.mp hy).2.2,mx y (mem_univ _)⟩
  refine ⟨W,(regular x).trans (many.trans sz),?_⟩
  intro c hc sub
  obtain ⟨T,hTc,hT,big⟩ := hot _ hc
  have small := band_codegree h comparable T hT (hTc.trans sub)
  have inc : (leafSet G T ∩ c).card ≤ (leafSet G T ∩ W).card :=
    card_le_card fun _ hx => mem_inter.mpr ⟨(mem_inter.mp hx).1,sub (mem_inter.mp hx).2⟩
  omega

#print axioms cell_independence

end FCAsym
