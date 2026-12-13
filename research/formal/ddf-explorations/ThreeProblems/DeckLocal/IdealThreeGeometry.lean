import DeckLocal.IdealThreeBoundary

/-! Ordinary partial sources have their entire past inside the common past.
A partial source among the exceptional points has strictly larger past. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {n : ℕ}

theorem extrema_ordinary (P : BoundedCausalSet (Fin n)) :
    P.bot∉exceptionalIdeals P.before ∧ P.top∉exceptionalIdeals P.before := by
  classical
  have below (y : Fin n) : ¬P.before y P.bot := by
    by_cases eqn : y=P.bot
    · exact eqn ▸ P.irrefl P.bot
    · exact fun g => P.asymm g (P.bot_before y eqn)
  have above (y : Fin n) : ¬P.before P.top y := by
    by_cases eqn : y=P.top
    · exact eqn ▸ P.irrefl P.top
    · exact fun g => P.asymm g (P.before_top y eqn)
  have a : ComparableIdeal P.before P.bot := fun _ => Or.inr (fun x p => (below x p).elim)
  have b : ComparableIdeal P.before P.top := fun y => Or.inl (fun x p => P.before_top x (fun e => above y (e ▸ p)))
  simp [exceptionalIdeals,a,b]

theorem partial_outside_agree {r : Fin n → Fin n → Prop} [DecidableRel r]
    (small : (exceptionalIdeals r).card≤3) {x y z : Fin n}
    (hx : x∈partialRows r (exceptionalIdeals r)) (hy : y∈partialRows r (exceptionalIdeals r))
    (hz : z∉exceptionalIdeals r) : r x z ↔ r y z := by
  rcases three_boundary small hz with lo|hi
  · obtain ⟨a,ha,xa⟩ := (partial_witness hx).2
    obtain ⟨b,hb,yb⟩ := (partial_witness hy).2
    exact ⟨fun p => (xa (lo a ha x p)).elim,fun p => (yb (lo b hb y p)).elim⟩
  · obtain ⟨a,ha,xa⟩ := (partial_witness hx).1
    obtain ⟨b,hb,yb⟩ := (partial_witness hy).1
    exact ⟨fun _ => hi b hb y yb,fun _ => hi a ha x xa⟩

theorem ordinary_past_bounded (P : BoundedCausalSet (Fin n)) [DecidableRel P.before]
    (small : (exceptionalIdeals P.before).card≤3) {x : Fin n}
    (active : x∈partialRows P.before (exceptionalIdeals P.before)) (outside : x∉exceptionalIdeals P.before) :
    inDeg P.before x∈Icc 1 (commonPoints P.before (exceptionalIdeals P.before)).card := by
  obtain ⟨a,ha,xa⟩ := (partial_witness active).1
  obtain ⟨b,hb,xb⟩ := (partial_witness active).2
  have ne : x≠P.bot := fun eqn => xb (eqn ▸ P.bot_before b (fun e => (extrema_ordinary P).1 (e ▸ hb)))
  refine mem_Icc.mpr ⟨card_pos.mpr ⟨P.bot,mem_filter.mpr ⟨mem_univ _,P.bot_before x ne⟩⟩,?_⟩
  rcases three_boundary small outside with down|up
  · apply card_le_card
    intro z hz
    exact mem_filter.mpr ⟨mem_univ _,fun c hc => down c hc z (mem_filter.mp hz).2⟩
  · exact (P.irrefl x (up a ha x xa)).elim

theorem exception_past_large {r : Fin n → Fin n → Prop} [DecidableRel r] {x : Fin n}
    (hx : x∈exceptionalIdeals r) : (commonPoints r (exceptionalIdeals r)).card < inDeg r x := by
  classical
  obtain ⟨y,hy,xy,_⟩ := exceptional_neighbor hx
  apply card_lt_card
  apply ssubset_iff_subset_ne.mpr
  refine ⟨fun z hz => mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hz).2 x hx⟩,?_⟩
  intro eqn
  apply xy
  intro z zx
  have mem : z∈commonPoints r (exceptionalIdeals r) := eqn ▸ mem_filter.mpr ⟨mem_univ _,zx⟩
  exact (mem_filter.mp mem).2 y hy

theorem exceptional_geometry (P : BoundedCausalSet (Fin n)) [DecidableRel P.before]
    (small : (exceptionalIdeals P.before).card≤3)
    (names : Set.InjOn (Height.label P.before) ↑(exceptionalIdeals P.before)) :
    RowGeometry P.before (exceptionalIdeals P.before) := by
  refine ⟨partial_outside_agree small,?_⟩
  intro x y hx hy label
  have same : inDeg P.before x=inDeg P.before y := congrArg Prod.snd label
  by_cases xi : x∈exceptionalIdeals P.before
  · by_cases yi : y∈exceptionalIdeals P.before
    · exact fun _ => names xi yi label ▸ Iff.rfl
    · have low := (mem_Icc.mp (ordinary_past_bounded P small hy yi)).2
      have high := exception_past_large xi
      omega
  · exact equal_ideals (ordinary_of_notMem xi) same

#print axioms exceptional_geometry
end DeckLocal.Ideal

