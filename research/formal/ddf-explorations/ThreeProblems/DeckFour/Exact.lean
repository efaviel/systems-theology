import DeckFour.Coverage
import DeckFour.Ordered

/-!
# Exact four-deck thresholds for bounded causal sets

Through nine events, two integer moments alone force isomorphism or
time reversal. The first is read from the degree profile, the second from
the directed four-deck. Wave 18 supplies a connected ten-event witness.
-/

namespace DeckFour

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-- The two moments suffice on every size through nine events. -/
theorem two_moments_reconstruct {n : ℕ} (hn : n ≤ 9)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hd : degreeMoment A.before = degreeMoment B.before)
    (hq : deckMoment A.before = deckMoment B.before) :
    IsoOrDual A.before B.before := by
  interval_cases n
  · exact Fin.elim0 A.bot
  · exact Or.inl (bounded_one_unique A B)
  · exact separation cover0 ordered0 A B hd hq
  · exact separation cover1 ordered1 A B hd hq
  · exact separation cover2 ordered2 A B hd hq
  · exact separation cover3 ordered3 A B hd hq
  · exact separation cover4 ordered4 A B hd hq
  · exact separation cover5 ordered5 A B hd hq
  · exact separation cover6 ordered6 A B hd hq
  · exact separation cover7 ordered7 A B hd hq

/-- The first loss of information from keeping only these moments is at ten events. -/
theorem two_moment_threshold :
    IsLeast {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
      (_ : DecidableRel B.before), degreeMoment A.before = degreeMoment B.before ∧
      deckMoment A.before = deckMoment B.before ∧ ¬ IsoOrDual A.before B.before} 10 := by
  constructor
  · have hw : 10 ∈ CollisionSizes 4 :=
      connected_five_invariant_causal_deck_linear_bounds.2.2.2.1 4 (by decide)
    obtain ⟨A,B,da,db,h5,hdeck,hne⟩ := hw
    refine ⟨A,B,da,db,?_,deckMoment_of_sameDeck (hdeck ⟨4,by decide⟩),hne⟩
    unfold degreeMoment
    rw [h5.2.2.2.1]
  · rintro n ⟨A,B,da,db,hd,hq,hne⟩
    by_contra hlt
    exact hne (two_moments_reconstruct (by omega) A B hd hq)

/-- Every collision retaining the four-deck needs at least ten events. -/
theorem four_deck_floor {k n : ℕ} (hk : 4 ≤ k) (h : n ∈ CollisionSizes k) : 10 ≤ n := by
  by_contra hsmall
  obtain ⟨A,B,da,db,h5,hdeck,hne⟩ := h
  have hd := h5.2.2.2.1
  refine hne (two_moments_reconstruct (by omega) A B ?_
    (deckMoment_of_sameDeck (hdeck ⟨4, by omega⟩)))
  unfold degreeMoment
  rw [hd]

/-- Both minima are attained by the connected ten-event witness. -/
theorem exact_four_deck :
    sInf (CollisionSizes 4) = 10 ∧ sInf (ConnectedCollisionSizes 4) = 10 := by
  obtain ⟨bounds,_,_,witness,_⟩ := connected_five_invariant_causal_deck_linear_bounds
  have hm : (CollisionSizes 4).Nonempty := ⟨10,witness 4 (by decide)⟩
  have low := four_deck_floor (k := 4) (by decide) (Nat.sInf_mem hm)
  obtain ⟨_,middle,high⟩ := bounds 4
  constructor <;> omega

/-- A common lower bound for all higher levels. -/
theorem improved_window (k : ℕ) (hk : 4 ≤ k) :
    max 10 (k+3) ≤ sInf (CollisionSizes k) ∧
    sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
    sInf (ConnectedCollisionSizes k) ≤ 2*k+2 := by
  obtain ⟨bounds,_,_,witness,_⟩ := connected_five_invariant_causal_deck_linear_bounds
  have hm : (CollisionSizes k).Nonempty := ⟨_,witness k (by omega)⟩
  have low := four_deck_floor hk (Nat.sInf_mem hm)
  obtain ⟨floor,middle,high⟩ := bounds k
  exact ⟨by omega, middle, by omega⟩

end DeckFour

#print axioms DeckFour.two_moments_reconstruct
#print axioms DeckFour.two_moment_threshold
#print axioms DeckFour.exact_four_deck
#print axioms DeckFour.improved_window
