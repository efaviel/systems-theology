import DeckLocal.IdealThreeGeometry

/-! A causal arrow between two of three exceptional columns forces three
distinct joint degree colors among the partially incident sources. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r] {C : Finset (Fin n)}

theorem partial_of_witnesses {x a b : Fin n} (ha : a∈C) (hb : b∈C) (xa : r x a) (xb : ¬r x b) :
    x∈partialRows r C := by
  apply mem_filter.mpr
  refine ⟨mem_univ _,card_pos.mpr ⟨a,mem_filter.mpr ⟨ha,xa⟩⟩,card_lt_card ?_⟩
  apply ssubset_iff_subset_ne.mpr
  refine ⟨filter_subset _ _,?_⟩
  intro eqn
  have inside : b∈rowMask r C x := by rw [eqn]; exact hb
  exact xb (mem_filter.mp inside).2

theorem two_colors_exclude_arrow (P : BoundedCausalSet (Fin n)) [DecidableRel P.before]
    (small : (exceptionalIdeals P.before).card≤3)
    (two : ((partialRows P.before (exceptionalIdeals P.before)).image (rowCode P.before)).card≤2)
    {c d : Fin n} (hc : c∈exceptionalIdeals P.before) (hd : d∈exceptionalIdeals P.before) : ¬P.before c d := by
  classical
  intro edge
  let C := exceptionalIdeals P.before
  let E := partialRows P.before C
  have incl : PastSubset P.before c d := fun _ v => P.trans v edge
  have cd : c≠d := fun eqn => P.irrefl d (eqn ▸ edge)
  obtain ⟨u,hu,cu,uc⟩ := exceptional_neighbor hc
  have cn : c≠u := fun eqn => cu (eqn ▸ fun _ v => v)
  have dn : d≠u := fun eqn => cu (eqn ▸ incl)
  have sub : ({c,d,u} : Finset (Fin n))⊆C := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hc (And.intro hd hu)
  have eqn := Finset.eq_of_subset_of_card_le sub (show C.card≤({c,d,u} : Finset (Fin n)).card by simpa [C,cd,cn,dn] using small)
  obtain ⟨v,hv,dv,vd⟩ := exceptional_neighbor hd
  have list : v=c ∨ v=d ∨ v=u := by simpa [← eqn] using (show v∈C from hv)
  have veq : v=u := by
    rcases list with e|e|e
    · exact (vd (e ▸ incl)).elim
    · subst v
      exact (dv (fun _ g => g)).elim
    · exact e
  subst v
  obtain ⟨a,ac,au⟩ : ∃ a,P.before a c ∧ ¬P.before a u := by by_contra! all; exact cu all
  obtain ⟨b,bu,bd⟩ : ∃ b,P.before b u ∧ ¬P.before b d := by by_contra! all; exact vd all
  have ad := P.trans ac edge
  have bc : ¬P.before b c := fun rel => bd (P.trans rel edge)
  have actA : a∈E := partial_of_witnesses hc hu ac au
  have actB : b∈E := partial_of_witnesses hu hd bu bd
  have actC : c∈E := partial_of_witnesses hd hc edge (P.irrefl c)
  have ordinaryA : a∉C := fun hit => P.irrefl c ((unique_internal_source P.toCausalSet small hit hc actA actC) ▸ ac)
  have ordinaryB : b∉C := by
    intro hit
    have ne := unique_internal_source P.toCausalSet small hit hc actB actC
    exact bd (ne.symm ▸ edge)
  have colors {x y : Fin n} (hx : x∈E) (hy : y∈E) (lab : rowCode P.before x=rowCode P.before y) :
      (rowMask P.before C x).card=(rowMask P.before C y).card := by
    have outside : rowMask P.before (univ\C) x=rowMask P.before (univ\C) y := by
      ext z
      by_cases hit : z∈C
      · simp [rowMask,hit]
      · simp [rowMask,hit,partial_outside_agree small hx hy hit]
    have same : outDeg P.before x=outDeg P.before y := congrArg Prod.fst (rowCode_inj _ lab)
    rw [row_split P.before C x,row_split P.before C y,outside] at same
    exact Nat.add_right_cancel same
  have ab : rowCode P.before a≠rowCode P.before b := by
    intro lab
    have counts := colors actA actB lab
    rw [← eqn] at counts
    simp [rowMask,Finset.filter_insert,Finset.filter_singleton,ac,ad,au,bc,bd,bu,cd] at counts
  have large := exception_past_large hc
  have exceptionalColor {x : Fin n} (hx : x∈E) (out : x∉C) : rowCode P.before x≠rowCode P.before c := by
    intro lab
    have low := (mem_Icc.mp (ordinary_past_bounded P small hx out)).2
    have eqd : inDeg P.before x=inDeg P.before c := congrArg Prod.snd (rowCode_inj _ lab)
    omega
  have ca := exceptionalColor actA ordinaryA
  have cb := exceptionalColor actB ordinaryB
  let f := rowCode P.before
  have sz : ({f a,f b,f c} : Finset ℕ).card=3 := by simp [f,ab,ca,cb]
  have subC : ({f a,f b,f c} : Finset ℕ)⊆E.image f := by
    simp only [insert_subset_iff,singleton_subset_iff]
    exact ⟨mem_image.mpr ⟨a,actA,rfl⟩,mem_image.mpr ⟨b,actB,rfl⟩,mem_image.mpr ⟨c,actC,rfl⟩⟩
  have bound := card_le_card subC
  change (E.image f).card≤2 at two
  omega

#print axioms two_colors_exclude_arrow
end DeckLocal.Ideal

