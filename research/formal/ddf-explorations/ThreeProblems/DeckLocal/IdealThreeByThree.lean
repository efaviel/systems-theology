import DeckLocal.IdealThreeCollision

/-! At most three exceptional pasts and three exceptional futures can be
resolved from seven-event cards and the joint degree profile at every order. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem named_fiber_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 2≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (three : (exceptionalIdeals P.before).card≤3)
    (room : (exceptionalIdeals (flipRel P.before)).card+2*(exceptionalIdeals P.before).card+1≤2*k)
    (names : Set.InjOn (Height.label P.before) ↑(exceptionalIdeals P.before)) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  let C := exceptionalIdeals P.before
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let R := pullOrder e Q.toCausalSet
  let iso := pullIso e Q.toCausalSet
  have outgoing (x) : outDeg P.before x=outDeg R.before x := (deg x).1.symm.trans (outDeg_congr iso x).symm
  have incoming (x) : inDeg P.before x=inDeg R.before x := (deg x).2.symm.trans (inDeg_congr iso x).symm
  have fixed := fixed_of_margins outgoing incoming
  have h : RegionAligned P.before R.before C :=
    ⟨outgoing,incoming,fun x y miss => (fixed y (ordinary_of_notMem miss) x).symm⟩
  have geo := exceptional_geometry P three names
  have mom := momentData_congr iso (Height.momentData_of_sameDeck deck lo (by omega))
  have size : C.card≤3 := three
  have rows : (partialRows P.before C).card≤(exceptionalIdeals (flipRel P.before)).card := card_le_card (partial_is_opposite three)
  change (exceptionalIdeals (flipRel P.before)).card+2*C.card+1≤2*k at room
  have enough (z : Fin n) (hz : z∈C) :
      (lost P.before R.before z).val.map (rowCode P.before)=(lost R.before P.before z).val.map (rowCode P.before) := by
    obtain ⟨sizes,cap⟩ := h.loss_count z
    apply matched_rows_of_powers _ _ _ sizes
    intro j hj
    exact h.target_power names mom z hz j (by omega)
  obtain ⟨g⟩ := iso_of_tagged_rows P.toCausalSet R.before C h geo three
    (fun tag z hz => h.named_of_multiset z (enough z hz) tag)
  exact ⟨g.trans iso⟩

theorem three_by_three_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (past : (exceptionalIdeals P.before).card≤3) (future : (exceptionalIdeals (flipRel P.before)).card≤3) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  let q := flipRel P.before
  by_cases names : Set.InjOn (Height.label q) ↑(exceptionalIdeals q)
  · have flipProfile : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,profile]
    obtain ⟨e⟩ := named_fiber_reconstruct (Separation.reverseOrder P) (Separation.reverseOrder Q) lo (by omega)
      flipProfile (Separation.sameDeck_flip deck) future (show (exceptionalIdeals P.before).card+
        2*(exceptionalIdeals (flipRel P.before)).card+1≤2*k by omega) names
    exact ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩
  · have repeated : FourOrRepeated q := by
      right
      by_contra! unique
      apply names
      intro x hx y hy eqn
      by_contra ne
      exact unique x hx y hy ne eqn
    exact sparse_two_color_reconstruct P Q lo budget profile deck past (collision_partial_colors past future repeated)

theorem collision_four_without_upper_bound {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (budget : 7≤k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k) (apart : ¬IsoOrDual P.before Q.before) :
    (4≤(exceptionalIdeals P.before).card ∨ 4≤(exceptionalIdeals (flipRel P.before)).card) ∧
    (4≤(exceptionalIdeals Q.before).card ∨ 4≤(exceptionalIdeals (flipRel Q.before)).card) := by
  constructor
  · by_contra! both
    exact apart (Or.inl (three_by_three_reconstruct P Q lo budget five.2.2.2.1 deck (by omega) (by omega)))
  · by_contra! both
    obtain ⟨e⟩ := three_by_three_reconstruct Q P lo budget five.2.2.2.1.symm (DeckLocal.sameDeck_symm deck)
      (by omega) (by omega)
    exact apart (Or.inl ⟨e.symm⟩)

theorem nine_named_three_eleven {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (past : (exceptionalIdeals P.before).card≤3) (future : (exceptionalIdeals (flipRel P.before)).card≤11)
    (names : Set.InjOn (Height.label P.before) ↑(exceptionalIdeals P.before)) :
    Nonempty (P.before ≃r Q.before) :=
  named_fiber_reconstruct P Q lo (by decide) five.2.2.2.1 deck past (by omega) names

#print axioms named_fiber_reconstruct
#print axioms nine_named_three_eleven
#print axioms three_by_three_reconstruct
#print axioms collision_four_without_upper_bound

end DeckLocal.Ideal

