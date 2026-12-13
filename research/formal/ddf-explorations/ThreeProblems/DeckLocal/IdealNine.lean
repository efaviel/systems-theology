import DeckLocal.IdealRigidity
import DeckLocal.IdealLinear
import DeckLocal.IdealOrientation

/-! A single pair of incomparable principal ideals cannot support a bounded
deck collision at any order n at most 2k-1. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem all_comparable {α : Type} {r : α → α → Prop} {c d : α}
    (comp : ComparableOutside r c d) (none : ¬∃ a b,Crossing r a b c d) (y : α) :
    ComparableIdeal r y := by
  apply comparable_of_no_crossing _ y
  intro a b u v sq
  have endpoint {a b u v : α} (s : Crossing r a b u v) : u=c ∨ u=d := by
    by_contra h
    obtain ⟨hc,hd⟩ := not_or.mp h
    rcases comp u hc hd v with lo | hi
    · exact s.bc (lo b s.bd)
    · exact s.ad (hi a s.ac)
  rcases endpoint sq with rfl | rfl <;> rcases endpoint sq.exchangeChains with rfl | rfl
  · exact sq.cols rfl
  · exact none ⟨a,b,sq⟩
  · exact none ⟨b,a,sq.exchangeChains⟩
  · exact sq.cols rfl

theorem two_ideal_reconstruct {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before=degreeProfile Q.before) (deck : SameDeck P.before Q.before k)
    (hkn : k≤n) (room : n+1≤2*k) (c d : Fin n) (comp : ComparableOutside P.before c d) :
    Nonempty (P.before ≃r Q.before) := by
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
      have cap := exclusive_capacity P sq
      simp only [Fintype.card_fin] at cap
      obtain ⟨one,two⟩ := h.exclusive_parts
      have sides := h.equal_losses
      have near : (lost P.before R.before c).card+3≤k := by omega
      by_cases eqn : outDeg P.before c=outDeg P.before d ∧ inDeg P.before c=inDeg P.before d
      · have ss := exclusive_same eqn.2
        have rest : (kept P.before R.before c d).card=(kept P.before R.before d c).card := by omega
        have budget : (lost P.before R.before c).card+(kept P.before R.before c d).card+3≤k := by omega
        have dich := fork_disjunction _ _ _ _ (inDeg P.before) sides rest (fun i j ij =>
          h.vanish i j ((fork_power_eq deck hkn i j (by omega)).trans (fork_congr iso i j).symm))
        rcases dich with same | flip
        · exact h.iso_of_matched P.toCausalSet comp same
        · exact h.iso_of_kept P sq comp eqn.1 eqn.2 flip
      · obtain ⟨b,sep⟩ : ∃ b,upperDegree P.before b c≠upperDegree P.before b d := by
          by_cases o : outDeg P.before c=outDeg P.before d
          · exact ⟨false,fun z => eqn ⟨o,z⟩⟩
          · exact ⟨true,o⟩
        have hn : 0<n := by have := P.bot.isLt; omega
        apply h.iso_of_matched P.toCausalSet comp
        apply matched_rows_of_powers _ _ _ sides
        intro i hi
        exact h.matched_power b i sep ((upperProbe_deck deck hkn hn b i (by omega)).trans
          (upperProbe_congr iso b i).symm)
    · exact ⟨⟨Equiv.refl _,fun {x y} => fixed y (all_comparable comp has y) x⟩⟩
  obtain ⟨f⟩ := localIso
  exact ⟨f.trans iso⟩

theorem nine_two_ideals {n : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (lo : 9≤n) (hi : n≤17)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before 9)
    (c d : Fin n) (comp : ComparableOutside P.before c d) : Nonempty (P.before ≃r Q.before) :=
  two_ideal_reconstruct P Q five.2.2.2.1 deck lo (by omega) c d comp

theorem collision_ideal_floor {n k : ℕ} (P Q : BoundedCausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before] (hkn : k≤n) (room : n+1≤2*k)
    (five : SameFiveInvariants P Q) (deck : SameDeck P.before Q.before k)
    (apart : ¬IsoOrDual P.before Q.before) (c d : Fin n) :
    (∃ y, y≠c ∧ y≠d ∧ ¬ComparableIdeal P.before y) ∧
    (∃ y, y≠c ∧ y≠d ∧ ¬ComparableIdeal Q.before y) := by
  classical
  constructor
  · by_contra! none
    exact apart (Or.inl (two_ideal_reconstruct P Q five.2.2.2.1 deck hkn room c d none))
  · by_contra! none
    obtain ⟨e⟩ := two_ideal_reconstruct Q P five.2.2.2.1.symm (DeckLocal.sameDeck_symm deck)
      hkn room c d none
    exact apart (Or.inl ⟨e.symm⟩)

#print axioms two_ideal_reconstruct
#print axioms nine_two_ideals
#print axioms collision_ideal_floor

end DeckLocal.Ideal

