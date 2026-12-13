import DeckLocal.IdealThreeWideCapacity

/-! A nine-deck collision below eighteen events requires either four
exceptional principal ideals or a repeated joint degree among them, in
both time directions and in both orders. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem three_exceptional_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (hk : 4≤k)
    (hi : n+4≤2*k+(k-2)/2) (profile : degreeProfile P.before=degreeProfile Q.before)
    (deck : SameDeck P.before Q.before k) (three : (exceptionalIdeals P.before).card=3)
    (names : Set.InjOn (Height.label P.before) ↑(exceptionalIdeals P.before)) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  let C := exceptionalIdeals P.before
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let R := pullOrder e Q.toCausalSet
  let iso := pullIso e Q.toCausalSet
  have outgoing (x) : outDeg P.before x=outDeg R.before x :=
    (deg x).1.symm.trans (outDeg_congr iso x).symm
  have incoming (x) : inDeg P.before x=inDeg R.before x :=
    (deg x).2.symm.trans (inDeg_congr iso x).symm
  have fixed := fixed_of_margins outgoing incoming
  have h : RegionAligned P.before R.before C :=
    ⟨outgoing,incoming,fun x y out => (fixed y (ordinary_of_notMem out) x).symm⟩
  obtain ⟨U,code,small,cap⟩ := wide_palette P three
  have mom := momentData_congr iso (Height.momentData_of_sameDeck deck lo (by omega))
  have size : C.card=3 := three
  have identified (z : Fin n) (hz : z∈C) :
      (lost P.before R.before z).val.map (rowCode P.before)=(lost R.before P.before z).val.map (rowCode P.before) := by
    obtain ⟨sizes,budget⟩ := h.loss_count z
    apply matched_bounded _ _ _ U sizes (fun x hx => code x (h.loss_inside hx)) (fun x hx => code x (h.gain_inside hx))
    intro j jmax
    apply h.target_power names mom z hz j
    change (partialRows P.before C).card+(commonPoints P.before C).card+3≤n at cap
    change U.card≤2*(commonPoints P.before C).card+1 at small
    omega
  obtain ⟨f⟩ := iso_of_tagged_rows P.toCausalSet R.before C h (exceptional_geometry P three.le names) three.le
    (fun t z hz => h.named_of_multiset z (identified z hz) t)
  exact ⟨f.trans iso⟩

def FourOrRepeated {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : Prop :=
  4≤(exceptionalIdeals r).card ∨ ∃ x∈exceptionalIdeals r,∃ y∈exceptionalIdeals r,
    x≠y ∧ Height.label r x=Height.label r y

private theorem four_or_repeated {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤17)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before 9)
    (three : 3≤(exceptionalIdeals P.before).card) (apart : ¬Nonempty (P.before ≃r Q.before)) :
    FourOrRepeated P.before := by
  classical
  by_cases four : 4≤(exceptionalIdeals P.before).card
  · exact Or.inl four
  right
  by_contra! unique
  apply apart
  apply three_exceptional_reconstruct P Q lo (by decide) (by omega) profile deck (by omega)
  intro x hx y hy eqn
  by_contra neq
  exact unique x hx y hy neq eqn

theorem nine_collision_four_or_repeat {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤17)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) :
    FourOrRepeated P.before ∧ FourOrRepeated Q.before ∧
      FourOrRepeated (flipRel P.before) ∧ FourOrRepeated (flipRel Q.before) := by
  obtain ⟨a,b,c,d⟩ := nine_collision_floor_twenty_one P Q lo (by omega) five deck apart
  have profile := five.2.2.2.1
  have dualprofile : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
    rw [degreeProfile_flip,degreeProfile_flip,profile]
  have direct : ¬Nonempty (P.before ≃r Q.before) := fun h => apart (Or.inl h)
  have dual : ¬Nonempty ((flipRel P.before) ≃r (flipRel Q.before)) := by
    rintro ⟨e⟩
    exact direct ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩
  exact ⟨four_or_repeated P Q lo hi profile deck a direct,
    four_or_repeated Q P lo hi profile.symm (DeckLocal.sameDeck_symm deck) b (fun ⟨e⟩ => direct ⟨e.symm⟩),
    four_or_repeated (Separation.reverseOrder P) (Separation.reverseOrder Q) lo hi dualprofile
      (Separation.sameDeck_flip deck) c dual,
    four_or_repeated (Separation.reverseOrder Q) (Separation.reverseOrder P) lo hi dualprofile.symm
      (DeckLocal.sameDeck_symm (Separation.sameDeck_flip deck)) d (fun ⟨e⟩ => dual ⟨e.symm⟩)⟩

#print axioms three_exceptional_reconstruct
#print axioms nine_collision_four_or_repeat

end DeckLocal.Ideal

