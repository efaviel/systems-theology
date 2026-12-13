import DeckLocal.IdealFuture
import DeckLocal.IdealSupport

/-! The number of distinct indegrees on the exclusive rows is bounded by
the common part of the two ideals. This recovers the two-column orders
through size 21 from nine-event cards. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem refined_two_ideals {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (hkn : k≤n) (hk : 3≤k) (room : n+2≤2*k+(k+1)/2)
    (c d : Fin n) (comp : ComparableOutside P.before c d) : Nonempty (P.before ≃r Q.before) := by
  classical
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let R := pullOrder e Q.toCausalSet
  let iso := pullIso e Q.toCausalSet
  have outgoing (x) : outDeg P.before x=outDeg R.before x :=
    (deg x).1.symm.trans (outDeg_congr iso x).symm
  have incoming (x) : inDeg P.before x=inDeg R.before x :=
    (deg x).2.symm.trans (inDeg_congr iso x).symm
  have fixed := fixed_of_margins outgoing incoming
  have localIso : Nonempty (P.before ≃r R.before) := by
    by_cases has : ∃ a b,Crossing P.before a b c d
    · obtain ⟨a,b,sq⟩ := has
      have h : TwoColumns P.before R.before c d :=
        ⟨sq.cols,outgoing,incoming,fun x y yc yd => (fixed y (comp y yc yd) x).symm⟩
      let J := (shared P.before c d).card
      let U := Finset.Icc 1 J
      let A := lost P.before R.before c
      let B := lost R.before P.before c
      let C := kept P.before R.before c d
      let D := kept P.before R.before d c
      have ucard : U.card=J := by simp [U,Nat.card_Icc]
      have ca : ∀ x∈A,inDeg P.before x∈U := fun x hx => common_palette P sq comp (mem_exclusive.mpr
        ⟨(h.loss_data hx).1,(h.loss_data hx).2.1⟩)
      have cb : ∀ x∈B,inDeg P.before x∈U := fun x hx => common_palette_right P sq comp (mem_exclusive.mpr
        ⟨(h.swap.loss_data hx).2.2.2,(h.swap.loss_data hx).2.2.1⟩)
      have cc : ∀ x∈C,inDeg P.before x∈U := fun x hx => common_palette P sq comp (mem_exclusive.mpr
        ⟨(mem_kept.mp hx).1,(mem_kept.mp hx).2.1⟩)
      have cd : ∀ x∈D,inDeg P.before x∈U := fun x hx => common_palette_right P sq comp (mem_exclusive.mpr
        ⟨(mem_kept.mp hx).1,(mem_kept.mp hx).2.1⟩)
      have ab : A.card=B.card := h.equal_losses
      have dims : A.card+C.card+(B.card+D.card)+J+3≤n := by
        obtain ⟨u,v⟩ := h.exclusive_parts
        simpa only [u,v,Fintype.card_fin] using common_capacity P sq
      have near : min A.card (U.card-1)+3≤k := by omega
      by_cases eqn : outDeg P.before c=outDeg P.before d ∧ inDeg P.before c=inDeg P.before d
      · have eq := exclusive_same eqn.2
        obtain ⟨u,v⟩ := h.exclusive_parts
        have cdSize : C.card=D.card := by
          change (exclusive P.before c d).card=A.card+C.card at u
          change (exclusive P.before d c).card=B.card+D.card at v
          omega
        have close : min A.card (U.card-1)+min C.card (U.card-1)+3≤k := by omega
        have dich := fork_palette_disjunction A B C D (inDeg P.before) U ab cdSize ca cb cc cd
          (fun i j ij => h.vanish i j ((fork_power_eq deck hkn i j (by omega)).trans (fork_congr iso i j).symm))
        rcases dich with same|flip
        · exact h.iso_of_matched P.toCausalSet comp same
        · exact h.iso_of_kept P sq comp eqn.1 eqn.2 flip
      · obtain ⟨b,sep⟩ : ∃ b,upperDegree P.before b c≠upperDegree P.before b d := by
          by_cases o : outDeg P.before c=outDeg P.before d
          · exact ⟨false,fun z => eqn ⟨o,z⟩⟩
          · exact ⟨true,o⟩
        apply h.iso_of_matched P.toCausalSet comp
        apply matched_bounded A B (inDeg P.before) U ab ca cb
        intro i hi
        exact h.matched_power b i sep ((upperProbe_deck deck hkn (by omega) b i (by omega)).trans
          (upperProbe_congr iso b i).symm)
    · exact ⟨⟨Equiv.refl _,fun {x y} => fixed y (all_comparable comp has y) x⟩⟩
  obtain ⟨f⟩ := localIso
  exact ⟨f.trans iso⟩

theorem nine_two_ideals_twenty_one {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤21)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (c d : Fin n) (comp : ComparableOutside P.before c d ∨ ComparableOutside (flipRel P.before) c d) :
    Nonempty (P.before ≃r Q.before) := by
  rcases comp with direct|reverse
  · exact refined_two_ideals P Q five.2.2.2.1 deck lo (by decide) (by omega) c d direct
  · have flipped : degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before) := by
      rw [degreeProfile_flip,degreeProfile_flip,five.2.2.2.1]
    obtain ⟨e⟩ := refined_two_ideals (Separation.reverseOrder P) (Separation.reverseOrder Q)
      flipped (Separation.sameDeck_flip deck) lo (by decide) (by omega) c d reverse
    exact ⟨⟨e.toEquiv,fun {x y} => @e.map_rel_iff' y x⟩⟩

theorem nine_collision_floor_twenty_one {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤21)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (apart : ¬IsoOrDual P.before Q.before) :
    3≤(exceptionalIdeals P.before).card ∧ 3≤(exceptionalIdeals Q.before).card ∧
      3≤(exceptionalIdeals (flipRel P.before)).card ∧ 3≤(exceptionalIdeals (flipRel Q.before)).card := by
  classical
  have symmetric : SameFiveInvariants Q P := ⟨fun k => (five.1 k).symm,
    fun k => (five.2.1 k).symm,fun k => (five.2.2.1 k).symm,five.2.2.2.1.symm,
    fun k => (five.2.2.2.2 k).symm⟩
  have left (c d : Fin n) : ¬(ComparableOutside P.before c d ∨ ComparableOutside (flipRel P.before) c d) :=
    fun h => apart (Or.inl (nine_two_ideals_twenty_one P Q lo hi five deck c d h))
  have right (c d : Fin n) : ¬(ComparableOutside Q.before c d ∨ ComparableOutside (flipRel Q.before) c d) := by
    intro h
    obtain ⟨f⟩ := nine_two_ideals_twenty_one Q P lo hi symmetric (DeckLocal.sameDeck_symm deck) c d h
    exact apart (Or.inl ⟨f.symm⟩)
  refine ⟨three_of_avoid P.bot _ ?_,three_of_avoid Q.bot _ ?_,
    three_of_avoid P.bot _ ?_,three_of_avoid Q.bot _ ?_⟩
  · intro c d
    by_contra! none
    exact left c d (Or.inl none)
  · intro c d
    by_contra! none
    exact right c d (Or.inl none)
  · intro c d
    by_contra! none
    exact left c d (Or.inr none)
  · intro c d
    by_contra! none
    exact right c d (Or.inr none)

#print axioms nine_collision_floor_twenty_one
#print axioms refined_two_ideals
#print axioms nine_two_ideals_twenty_one

end DeckLocal.Ideal

