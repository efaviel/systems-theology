import DeckLocal.IdealThreeWeights

/-! In a three-ideal class a partially incident row has one of two future
degrees. Its past lies in the common intersection of the three ideals. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ}

def commonPoints (r : Fin n → Fin n → Prop) [DecidableRel r] (C : Finset (Fin n)) :=
  univ.filter fun x => ∀ z∈C,r x z

theorem three_palette (P : BoundedCausalSet (Fin n)) [DecidableRel P.before] (C : Finset (Fin n))
    (shape : IsExceptionClass P.before C) (three : C.card=3) :
    ∃ U : Finset ℕ,(∀ x∈partialRows P.before C,rowCode P.before x∈U) ∧
      U.card≤2*(commonPoints P.before C).card ∧
      (partialRows P.before C).card+(commonPoints P.before C).card+4≤n := by
  classical
  let E := partialRows P.before C
  let J := commonPoints P.before C
  have independent {c d : Fin n} (hc : c∈C) (hd : d∈C) : ¬P.before c d := by
    intro before
    have ne : c≠d := fun eqn => P.irrefl d (eqn ▸ before)
    exact shape.2 c hc d hd ne (fun _ h => P.trans h before)
  have two : 1<C.card := by omega
  have botOut : P.bot∉C := by
    intro mem
    obtain ⟨d,hd,dt⟩ := C.exists_mem_ne two P.bot
    exact independent mem hd (P.bot_before d dt)
  have topOut : P.top∉C := by
    intro mem
    obtain ⟨d,hd,dt⟩ := C.exists_mem_ne two P.top
    exact independent hd mem (P.before_top d dt)
  have topNone (z : Fin n) : ¬P.before P.top z := by
    by_cases eqn : z=P.top
    · exact eqn ▸ P.irrefl P.top
    · exact fun g => P.asymm g (P.before_top z eqn)
  have bounded (x : Fin n) (hx : x∈E) : inDeg P.before x∈Icc 1 J.card := by
    obtain ⟨⟨a,ha,xa⟩,⟨b,hb,xb⟩⟩ := partial_witness hx
    have nb : x≠P.bot := fun eqn => xb (eqn ▸ P.bot_before b (fun e => botOut (e ▸ hb)))
    refine mem_Icc.mpr ⟨card_pos.mpr ⟨P.bot,mem_filter.mpr ⟨mem_univ _,P.bot_before x nb⟩⟩,?_⟩
    apply card_le_card
    intro z hz
    have zx := (mem_filter.mp hz).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,fun c hc => ?_⟩
    by_cases eqn : c=a
    · exact eqn ▸ P.trans zx xa
    rcases shape.1 x (shape.partial_ordinary P.toCausalSet hx) c with lo|hi
    · exact (shape.2 c hc a ha eqn (fun u uC => P.trans (lo u uC) xa)).elim
    · exact hi z zx
  obtain ⟨g,modes⟩ : ∃ g : ℕ,∀ x∈E,outDeg P.before x=g+1 ∨ outDeg P.before x=g+2 := by
    by_cases existsRow : E.Nonempty
    · obtain ⟨a,ha⟩ := existsRow
      refine ⟨(rowMask P.before (univ\C) a).card,?_⟩
      intro x hx
      have same : rowMask P.before (univ\C) x=rowMask P.before (univ\C) a := by
        ext y
        by_cases hy : y∈C
        · simp [rowMask,hy]
        · simp [rowMask,hy,shape.outside_rows hx ha hy]
      have data := (mem_filter.mp hx).2
      rw [row_split P.before C x,same]
      omega
    · exact ⟨0,fun x hx => (existsRow ⟨x,hx⟩).elim⟩
  let U := Icc 1 J.card
  let L := U.image (fun i => i+(g+1)*(n+1))
  let R := U.image (fun i => i+(g+2)*(n+1))
  refine ⟨L∪R,?_,?_,?_⟩
  · intro x hx
    rcases modes x hx with left|right
    · exact mem_union_left _ (mem_image.mpr ⟨inDeg P.before x,bounded x hx,by simp [rowCode,tagCode,Height.label,left]⟩)
    · exact mem_union_right _ (mem_image.mpr ⟨inDeg P.before x,bounded x hx,by simp [rowCode,tagCode,Height.label,right]⟩)
  · have cnt := card_union_le L R
    have l : L.card≤U.card := card_image_le
    have r : R.card≤U.card := card_image_le
    change (L∪R).card≤2*J.card
    have eqn : U.card=J.card := by simp [U,Nat.card_Icc]
    omega
  · have ec : Disjoint E C := disjoint_left.mpr fun _ hx => shape.partial_ordinary P.toCausalSet hx
    have jc : Disjoint J C := disjoint_left.mpr (fun x j c => P.irrefl x ((mem_filter.mp j).2 x c))
    have ej : Disjoint E J := by
      apply disjoint_left.mpr
      intro x e j
      obtain ⟨b,hb,xb⟩ := (partial_witness e).2
      exact xb ((mem_filter.mp j).2 b hb)
    have out : P.top∉(E∪J)∪C := by
      intro hit
      rcases mem_union.mp hit with u|v
      · rcases mem_union.mp u with e|j
        · obtain ⟨a,_,g⟩ := (partial_witness e).1
          exact topNone a g
        · obtain ⟨a,ha⟩ := card_pos.mp (show 0<C.card by omega)
          exact topNone a ((mem_filter.mp j).2 a ha)
      · exact topOut v
    have cnt := card_le_univ (insert P.top ((E∪J)∪C))
    rw [card_insert_of_notMem out,card_union_of_disjoint (disjoint_union_left.mpr ⟨ec,jc⟩),
      card_union_of_disjoint ej,three,Fintype.card_fin] at cnt
    exact cnt

#print axioms three_palette

end DeckLocal.Ideal

