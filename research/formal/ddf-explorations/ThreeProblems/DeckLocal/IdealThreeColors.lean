import DeckLocal.IdealThreeAlign

/-! If the partially incident sources have two joint degree colors, each
target's total degree code determines its entire tagged incoming column. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {C : Finset (Fin n)}

theorem RegionAligned.scan_losses (h : RegionAligned r s C) {z : Fin n} (eqn : scan r z=scan s z) :
    powers (lost r s z) (rowCode r) 1=powers (lost s r z) (rowCode r) 1 := by
  classical
  have all := congrArg (fun x : ℕ => (x : ℤ)) eqn
  simp only [scan,Nat.cast_sum,Nat.cast_ite,Nat.cast_zero,←h.codes] at all
  have each (x : Fin n) :
      (if r x z then (rowCode r x : ℤ) else 0)-(if s x z then (rowCode r x : ℤ) else 0)=
        (if x∈lost r s z then (rowCode r x : ℤ) else 0)-(if x∈lost s r z then (rowCode r x : ℤ) else 0) := by
    by_cases a : r x z <;> by_cases b : s x z <;> simp [a,b]
  have sub := sub_eq_zero.mpr all
  simp only [←sum_sub_distrib,each] at sub
  simp only [sum_sub_distrib] at sub
  apply sub_eq_zero.mp
  simpa only [powers,pow_one,←sum_filter,filter_mem_eq_inter,univ_inter] using sub
theorem iso_of_two_colors (P : DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.CausalSet (Fin n))
    [DecidableRel P.before] (s : Fin n → Fin n → Prop) [DecidableRel s] (C : Finset (Fin n))
    (h : RegionAligned P.before s C) (geo : RowGeometry P.before C) (three : C.card≤3)
    (two : ((partialRows P.before C).image (rowCode P.before)).card≤2)
    (scans : ∀ z∈C,scan P.before z=scan s z) : Nonempty (P.before ≃r s) := by
  classical
  apply iso_of_tagged_rows P s C h geo three
  intro tag z hz
  apply h.named_of_multiset
  let U := (partialRows P.before C).image (rowCode P.before)
  obtain ⟨sizes,_⟩ := h.loss_count z
  apply matched_bounded _ _ _ U sizes (fun x hx => mem_image.mpr ⟨x,h.loss_inside hx,rfl⟩)
    (fun x hx => mem_image.mpr ⟨x,h.gain_inside hx,rfl⟩)
  intro j jmax
  have small : U.card≤2 := two
  have cases : j=0 ∨ j=1 := by omega
  rcases cases with rfl|rfl
  · simp [powers,sizes]
  · exact h.scan_losses (scans z hz)

theorem seven_deck_three_two_colors {k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (three : (exceptionalIdeals P.before).card≤3)
    (anti : ∀ x∈exceptionalIdeals P.before,∀ z∈exceptionalIdeals P.before,¬P.before x z)
    (two : ((partialRows P.before (exceptionalIdeals P.before)).image (rowCode P.before)).card≤2) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  let C := exceptionalIdeals P.before
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let R := pullOrder e Q.toCausalSet
  let f := pullIso e Q.toCausalSet
  have outgoing (x) : outDeg P.before x=outDeg R.before x := (deg x).1.symm.trans (outDeg_congr f x).symm
  have incoming (x) : inDeg P.before x=inDeg R.before x := (deg x).2.symm.trans (inDeg_congr f x).symm
  have fixed := fixed_of_margins outgoing incoming
  have h : RegionAligned P.before R.before C :=
    ⟨outgoing,incoming,fun x y out => (fixed y (ordinary_of_notMem out) x).symm⟩
  have size : C.card≤3 := three
  obtain ⟨p,out,into,tags⟩ := h.permute_scans (by
    intro j hj
    apply (scan_deck deck lo j (by omega)).trans
    symm
    exact Fintype.sum_equiv f.toEquiv _ _ (fun x => congrArg (·^j) (scanTag_congr f x)))
  have eqdeg (x) : Height.label P.before x=Height.label P.before (p x) :=
    rowCode_inj P.before ((scanTag_inj (tags x)).1.trans (h.codes (p x)).symm)
  let S := pullOrder p R
  let g := pullIso p R
  have fixedRow (x z : Fin n) : P.before x z ↔ P.before (p x) z := by
    by_cases mem : x∈C
    · exact future_eq_on_columns C (fun _ => ordinary_of_notMem) anti mem (into x mem) (congrArg Prod.fst (eqdeg x)) z
    · rw [out x mem]
  have moved : RegionAligned P.before S.before C := by
    refine ⟨fun x => (congrArg Prod.fst (eqdeg x)).trans ((h.out_eq _).trans (outDeg_congr g x).symm),
      fun x => (congrArg Prod.snd (eqdeg x)).trans ((h.in_eq _).trans (inDeg_congr g x).symm),?_⟩
    intro x y miss
    change P.before x y ↔ R.before (p x) (p y)
    rw [out y miss]
    exact (fixedRow x y).trans (h.fixed _ _ miss)
  have geo : RowGeometry P.before C := by
    refine ⟨partial_outside_agree three,?_⟩
    intro x y hx _ degs
    have notCol : x∉C := by
      obtain ⟨a,ha,xa⟩ := (partial_witness hx).1
      exact fun hxc => anti x hxc a ha xa
    exact equal_ideals (ordinary_of_notMem notCol) (congrArg Prod.snd degs)
  obtain ⟨v⟩ := iso_of_two_colors P.toCausalSet S.before C moved geo three two
    (fun z _ => (scanTag_inj ((tags z).trans (scanTag_congr g z).symm)).2)
  exact ⟨(v.trans g).trans f⟩

#print axioms seven_deck_three_two_colors
end DeckLocal.Ideal

