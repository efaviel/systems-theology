import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.PoolCenters
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDesign.PairCliqueFive
import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual.Embedding

/-!
# A five-clique is forbidden in every double link

The seven-point certificate assigns weights 3 to the two core points and
2 to each outer point. A five-clique in a double link would embed that
certificate. This improves the eight-center error from 36 to 32.
-/

namespace FCDesign.CliqueCenters

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCDual (maskFamily pullback_deficient)
open FCAsym (link mem_link)
open FCDesign.Centers

variable {α : Type} [DecidableEq α]

theorem sparse_eight {E : Family α} (pairs : ∀ q ∈ E, q.card = 2)
    (noFive : ∀ Y : Finset α, Y.card = 5 → ¬ Y.powersetCard 2 ⊆ E)
    {S : Finset α} (sc : S.card ≤ 8) : (E.filter fun q => q ⊆ S).card ≤ 24 := by
  classical
  let I := E.filter fun q => q ⊆ S
  let U := S.powersetCard 2
  have inc : I ⊆ U := by
    intro q hq
    obtain ⟨he,hs⟩ := mem_filter.mp hq
    exact mem_powersetCard.mpr ⟨hs,pairs q he⟩
  by_contra! large
  change 24 < I.card at large
  have full : S.card = 8 := by
    by_contra h
    have a := Nat.choose_le_choose 2 (show S.card ≤ 7 by omega)
    have b := card_le_card inc
    change I.card ≤ (S.powersetCard 2).card at b
    rw [card_powersetCard] at b
    norm_num [Nat.choose] at a
    omega
  let D := U \ I
  have few : D.card ≤ 3 := by
    have id : D.card = U.card-I.card := card_sdiff_of_subset inc
    have tot : U.card = 28 := by simp [U,full]; decide
    omega
  have two (q : D) : q.val.card = 2 := (mem_powersetCard.mp (mem_sdiff.mp q.property).1).2
  let choosePoint (q : D) := (card_pos.mp (show 0 < q.val.card by rw [two]; decide)).choose
  have chosen (q : D) : choosePoint q ∈ q.val := Classical.choose_spec _
  let R := D.attach.image choosePoint
  have rS : R ⊆ S := by
    intro x hx
    obtain ⟨q,_,rfl⟩ := mem_image.mp hx
    exact (mem_powersetCard.mp (mem_sdiff.mp q.property).1).1 (chosen q)
  have rc : R.card ≤ 3 := by
    have a : R.card ≤ D.attach.card := card_image_le
    simp only [card_attach] at a
    exact a.trans few
  obtain ⟨Y,hY,sz⟩ := exists_subset_card_eq (show 5 ≤ (S \ R).card by
    rw [card_sdiff_of_subset rS,full]; omega)
  apply noFive Y sz
  intro q hq
  obtain ⟨qs,siz⟩ := mem_powersetCard.mp hq
  by_contra he
  have hD : q ∈ D := mem_sdiff.mpr ⟨mem_powersetCard.mpr
    ⟨qs.trans (hY.trans sdiff_subset),siz⟩,fun h => he (mem_filter.mp h).1⟩
  let d : D := ⟨q,hD⟩
  have hR : choosePoint d ∈ R := mem_image.mpr ⟨d,mem_attach _ _,rfl⟩
  exact (mem_sdiff.mp (hY (qs (chosen d)))).2 hR

variable {n : ℕ} {G : Family (Fin n)}

private theorem shape : ∀ g ∈ maskFamily 7 FCDesign.PairCliqueFive.generators,
    ∃ i j : Fin 5, i ≠ j ∧
      g = {Fin.castAdd 5 (0 : Fin 2),Fin.castAdd 5 (1 : Fin 2),Fin.natAdd 2 i,Fin.natAdd 2 j} := by
  decide +kernel

theorem no_five_in_link (hn : PoonenNonFC G) (x y : Fin n) (Y : Finset (Fin n))
    (size : Y.card = 5) : ¬ Y.powersetCard 2 ⊆ link (link G x) y := by
  classical
  intro clique
  let f : Fin 5 ≃ Y := (Fintype.equivFinOfCardEq (by simpa using size)).symm
  let v (i : Fin 5) : Fin n := f i
  have hv : Function.Injective v := fun i j hij => f.injective (Subtype.ext hij)
  have edge (i j : Fin 5) (h : i ≠ j) : {v i,v j} ∈ link (link G x) y := by
    apply clique
    exact mem_powersetCard.mpr ⟨insert_subset (f i).property
      (singleton_subset_iff.mpr (f j).property),by simp [show v i ≠ v j from fun eq => h (hv eq)]⟩
  have xy : x ≠ y := by
    obtain ⟨hx,_⟩ := mem_link.mp (mem_link.mp (edge 0 1 (by decide))).2
    exact fun h => hx (mem_insert.mpr (.inl h))
  have avoid (i : Fin 5) : x ≠ v i ∧ y ≠ v i := by
    obtain ⟨j,hj⟩ : ∃ j : Fin 5, i ≠ j := by
      by_cases h : i = 0
      · exact ⟨1, by rw [h]; decide⟩
      · exact ⟨0,h⟩
    obtain ⟨hy,hg⟩ := mem_link.mp (edge i j hj)
    obtain ⟨hx,_⟩ := mem_link.mp hg
    exact ⟨fun h => hx (mem_insert_of_mem (mem_insert.mpr (.inl h))),
      fun h => hy (mem_insert.mpr (.inl h))⟩
  let c : Fin 2 → Fin n := ![x,y]
  let b : Fin 2 ⊕ Fin 5 ↪ Fin n := ⟨Sum.elim c v,by
    intro a b h
    cases a with
    | inl i =>
      cases b with
      | inl j => fin_cases i <;> fin_cases j <;> simp_all [c]
      | inr j => fin_cases i <;> simp_all [c]
    | inr i =>
      cases b with
      | inl j =>
        fin_cases j
        · exact ((avoid i).1 h.symm).elim
        · exact ((avoid i).2 h.symm).elim
      | inr j => exact congrArg Sum.inr (hv h)⟩
  let e : Fin 7 ↪ Fin n := finSumFinEquiv.symm.toEmbedding.trans b
  have left (a : Fin 2) : e (Fin.castAdd 5 a) = c a := by
    change b (finSumFinEquiv.symm (finSumFinEquiv (Sum.inl a))) = b (.inl a)
    rw [Equiv.symm_apply_apply]
  have right (a : Fin 5) : e (Fin.natAdd 2 a) = v a := by
    change b (finSumFinEquiv.symm (finSumFinEquiv (Sum.inr a))) = b (.inr a)
    rw [Equiv.symm_apply_apply]
  have embed : ∀ g ∈ maskFamily 7 FCDesign.PairCliqueFive.generators, g.map e ∈ G := by
    intro g hg
    obtain ⟨i,j,ne,rfl⟩ := shape g hg
    have eg := (mem_link.mp (mem_link.mp (edge i j ne)).2).2
    simp only [map_insert,map_singleton,left,right]
    exact eg
  rw [poonen_nonFC_iff_strict_separator,← deficient_extension_iff_strict_separator] at hn
  exact FCDesign.PairCliqueFive.positive (pullback_deficient e embed hn)

/-- This is the intrinsic pair-link bound. The matching-only error is 36. -/
theorem thirty_two (hu : FourUniform G) (hn : PoonenNonFC G) (x y : Fin n) :
    ∃ S : Finset (Fin n), S.card ≤ 8 ∧
      ((link (link G x) y).filter fun q => Disjoint q S).card ≤ 32 := by
  have pairs := FCAsym.uniform_link (d := 2) (FCAsym.uniform_link (d := 3) hu x) y
  obtain ⟨S,sc,off⟩ := graph_centers_precise pairs (FCAsym.link_matching_bound hu hn x y)
  have cap := sparse_eight pairs (no_five_in_link hn x y) sc
  exact ⟨S,sc,by omega⟩

theorem pool_thirty_two (hu : FourUniform G) (hn : PoonenNonFC G) (P : Finset (Fin n × Fin n)) :
    ∃ T : Family (Fin n), (∀ t ∈ T, t.card = 3) ∧ T.card ≤ 8*P.card ∧
      ((assigned G P).filter fun e => ∀ t ∈ T, ¬ t ⊆ e).card ≤ 32*P.card := by
  exact pool_cover_of (thirty_two hu hn) P


end FCDesign.CliqueCenters

