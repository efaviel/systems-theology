import DeckLocal.IdealThreeGeometry

/-! Counting the common past, ordinary partial rows and the three exceptional
columns leaves at most one extra partial row, inside the columns themselves. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ}

theorem wide_palette (P : BoundedCausalSet (Fin n)) [DecidableRel P.before]
    (three : (exceptionalIdeals P.before).card=3) :
    let C := exceptionalIdeals P.before
    let E := partialRows P.before C
    let J := commonPoints P.before C
    ∃ U : Finset ℕ,(∀ x∈E,rowCode P.before x∈U) ∧ U.card≤2*J.card+1 ∧ E.card+J.card+3≤n := by
  classical
  let C := exceptionalIdeals P.before
  let E := partialRows P.before C
  let J := commonPoints P.before C
  let A := E\C
  let B := E∩C
  have one : B.card≤1 := by
    apply card_le_one.mpr
    intro x hx y hy
    exact unique_internal_source P.toCausalSet three.le (mem_inter.mp hx).2 (mem_inter.mp hy).2
      (mem_inter.mp hx).1 (mem_inter.mp hy).1
  have count : A.card+B.card=E.card := card_sdiff_add_card_inter E C
  obtain ⟨g,modes⟩ : ∃ g : ℕ,∀ x∈E,outDeg P.before x=g+1 ∨ outDeg P.before x=g+2 := by
    by_cases ex : E.Nonempty
    · obtain ⟨a,ha⟩ := ex
      refine ⟨(rowMask P.before (univ\C) a).card,?_⟩
      intro x hx
      have same : rowMask P.before (univ\C) x=rowMask P.before (univ\C) a := by
        ext y
        by_cases hy : y∈C
        · simp [rowMask,hy]
        · simp [rowMask,hy,partial_outside_agree three.le hx ha hy]
      have data := (mem_filter.mp hx).2
      rw [row_split P.before C x,same]
      have cards : C.card=3 := three
      omega
    · exact ⟨0,fun x hx => (ex ⟨x,hx⟩).elim⟩
  let T := Icc 1 J.card
  let L := T.image (fun i => i+(g+1)*(n+1))
  let R := T.image (fun i => i+(g+2)*(n+1))
  let V := B.image (rowCode P.before)
  change ∃ U : Finset ℕ,(∀ x∈E,rowCode P.before x∈U) ∧ U.card≤2*J.card+1 ∧ E.card+J.card+3≤n
  refine ⟨L∪R∪V,?_,?_,?_⟩
  · intro x hx
    by_cases cx : x∈C
    · exact mem_union_right _ (mem_image.mpr ⟨x,mem_inter.mpr ⟨hx,cx⟩,rfl⟩)
    apply mem_union_left
    have degree := ordinary_past_bounded P three.le hx cx
    rcases modes x hx with left|right
    · exact mem_union_left _ (mem_image.mpr ⟨inDeg P.before x,degree,by simp [rowCode,tagCode,Height.label,left]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨inDeg P.before x,degree,by simp [rowCode,tagCode,Height.label,right]⟩)
  · have cnt := card_union_le L R
    have all := card_union_le (L∪R) V
    have l : L.card≤T.card := card_image_le
    have r : R.card≤T.card := card_image_le
    have v : V.card≤B.card := card_image_le
    have c : T.card=J.card := by simp [T,Nat.card_Icc]
    omega
  · have aj : Disjoint A J := by
      apply disjoint_left.mpr
      intro x hx hj
      obtain ⟨z,hz,no⟩ := (partial_witness (mem_sdiff.mp hx).1).2
      exact no ((mem_filter.mp hj).2 z hz)
    have ac : Disjoint A C := disjoint_left.mpr (fun _ hx => (mem_sdiff.mp hx).2)
    have jc : Disjoint J C := disjoint_left.mpr (fun x j c => P.irrefl x ((mem_filter.mp j).2 x c))
    have topNone (z : Fin n) : ¬P.before P.top z := by
      by_cases eqn : z=P.top
      · exact eqn ▸ P.irrefl P.top
      · exact fun g => P.asymm g (P.before_top z eqn)
    have out : P.top∉(A∪J)∪C := by
      intro hit
      rcases mem_union.mp hit with left|right
      · rcases mem_union.mp left with act|all
        · obtain ⟨a,_,rel⟩ := (partial_witness (mem_sdiff.mp act).1).1
          exact topNone a rel
        · obtain ⟨a,ha⟩ := card_pos.mp (show 0<C.card by change 0<(exceptionalIdeals P.before).card; omega)
          exact topNone a ((mem_filter.mp all).2 a ha)
      · exact (extrema_ordinary P).2 right
    have cnt := card_le_univ (insert P.top ((A∪J)∪C))
    rw [card_insert_of_notMem out,card_union_of_disjoint (disjoint_union_left.mpr ⟨ac,jc⟩),
      card_union_of_disjoint aj,Fintype.card_fin] at cnt
    have cards : C.card=3 := three
    omega

#print axioms wide_palette

end DeckLocal.Ideal

