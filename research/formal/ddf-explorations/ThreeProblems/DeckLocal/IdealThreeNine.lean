import DeckLocal.IdealThreeCapacity
import DeckLocal.IdealThreeMatch
import DeckLocal.IdealPalette

/-! The nine-event deck reconstructs a bounded order on at most
nineteen events with three mutually incomparable exceptional principal
ideals of distinct ambient joint degrees. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {C : Finset (Fin n)}

theorem RegionAligned.loss_inside (h : RegionAligned r s C) {x z : Fin n} (hx : x∈lost r s z) : x∈partialRows r C := by
  by_contra miss
  obtain ⟨rr,ss⟩ := mem_lost.mp hx
  exact ss ((h.nonpartial miss z).mp rr)

theorem RegionAligned.gain_inside (h : RegionAligned r s C) {x z : Fin n} (hx : x∈lost s r z) : x∈partialRows r C := by
  by_contra miss
  obtain ⟨ss,rr⟩ := mem_lost.mp hx
  exact rr ((h.nonpartial miss z).mpr ss)

theorem RegionAligned.loss_count (h : RegionAligned r s C) (z : Fin n) :
    (lost r s z).card=(lost s r z).card ∧ (lost r s z).card+(lost s r z).card≤(partialRows r C).card := by
  let A := univ.filter (fun x => r x z)
  let B := univ.filter (fun x => s x z)
  have a : A\B=lost r s z := by ext x; simp [A,B]
  have b : B\A=lost s r z := by ext x; simp [A,B]
  have sep : Disjoint (lost r s z) (lost s r z) :=
    disjoint_left.mpr (fun x l g => (mem_lost.mp l).2 (mem_lost.mp g).1)
  have contains : lost r s z∪lost s r z⊆partialRows r C := union_subset (fun _ => h.loss_inside) (fun _ => h.gain_inside)
  refine ⟨?_,?_⟩
  · rw [← a,← b]
    exact card_sdiff_comm (show A.card=B.card from h.in_eq z)
  · exact card_union_of_disjoint sep ▸ card_le_card contains

theorem RegionAligned.named_of_multiset (h : RegionAligned r s C) (z : Fin n)
    (same : (lost r s z).val.map (rowCode r)=(lost s r z).val.map (rowCode r)) (t : Height.Degree) :
    ((tagRows r C t).filter (r · z)).card=((tagRows r C t).filter (s · z)).card := by
  classical
  let T := tagRows r C t
  by_cases occ : T.Nonempty
  · obtain ⟨a,ha⟩ := occ
    have degree : Height.label r a=t := (mem_filter.mp ha).2
    have tag (x) : rowCode r x=rowCode r a ↔ Height.label r x=t := by
      rw [← degree]
      exact ⟨rowCode_inj r,fun eq => congrArg (tagCode n) eq⟩
    have tally (V : Finset (Fin n)) (sub : V⊆partialRows r C) :
        (V.filter (·∈T)).card=(V.val.map (rowCode r)).count (rowCode r a) := by
      have sameSet : V.filter (·∈T)=V.filter (fun x => rowCode r x=rowCode r a) := by
        apply filter_congr
        intro x hx
        simp [T,tagRows,sub hx,tag x]
      rw [sameSet]
      simp [Multiset.count,Multiset.countP_map,← Finset.filter_val,eq_comm]
    let A := T.filter (r · z)
    let B := T.filter (s · z)
    have l : A\B=(lost r s z).filter (·∈T) := by
      ext x
      simp only [A,B,mem_filter,mem_sdiff,mem_lost]
      tauto
    have g : B\A=(lost s r z).filter (·∈T) := by
      ext x
      simp only [A,B,mem_filter,mem_sdiff,mem_lost]
      tauto
    apply card_sdiff_eq_card_sdiff_iff.mp
    change (A\B).card=(B\A).card
    rw [l,g,tally _ (fun _ => h.loss_inside),tally _ (fun _ => h.gain_inside),same]
  · have empty := not_nonempty_iff_eq_empty.mp occ
    change (T.filter (r · z)).card=(T.filter (s · z)).card
    simp [empty]

theorem three_ideal_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : k≤n) (hk : 4≤k) (hi : n+3≤2*k+(k-1)/2)
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (C : Finset (Fin n)) (three : C.card=3) (shape : IsExceptionClass P.before C)
    (names : Set.InjOn (Height.label P.before) ↑C) : Nonempty (P.before ≃r Q.before) := by
  classical
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let R := pullOrder e Q.toCausalSet
  let iso := pullIso e Q.toCausalSet
  have outgoing (x) : outDeg P.before x=outDeg R.before x :=
    (deg x).1.symm.trans (outDeg_congr iso x).symm
  have incoming (x) : inDeg P.before x=inDeg R.before x :=
    (deg x).2.symm.trans (inDeg_congr iso x).symm
  have fixed := fixed_of_margins outgoing incoming
  have h : RegionAligned P.before R.before C :=
    ⟨outgoing,incoming,fun x y out => (fixed y (shape.1 y out) x).symm⟩
  obtain ⟨U,code,small,cap⟩ := three_palette P C shape three
  have mom := momentData_congr iso (Height.momentData_of_sameDeck deck lo (by omega))
  have identified (z : Fin n) (hz : z∈C) :
      (lost P.before R.before z).val.map (rowCode P.before)=(lost R.before P.before z).val.map (rowCode P.before) := by
    obtain ⟨sizes,budget⟩ := h.loss_count z
    apply matched_bounded _ _ _ U sizes (fun x hx => code x (h.loss_inside hx)) (fun x hx => code x (h.gain_inside hx))
    intro j jmax
    apply h.target_power names mom z hz j
    omega
  obtain ⟨f⟩ := iso_of_named_columns P.toCausalSet R.before C h shape three.le
    (fun t z hz => h.named_of_multiset z (identified z hz) t)
  exact ⟨f.trans iso⟩

theorem three_nine_reconstruct {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤19)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (C : Finset (Fin n)) (three : C.card=3) (shape : IsExceptionClass P.before C)
    (names : Set.InjOn (Height.label P.before) ↑C) : Nonempty (P.before ≃r Q.before) :=
  three_ideal_reconstruct P Q lo (by decide) (by omega) five.2.2.2.1 deck C three shape names

#print axioms three_ideal_reconstruct
#print axioms three_nine_reconstruct

end DeckLocal.Ideal

