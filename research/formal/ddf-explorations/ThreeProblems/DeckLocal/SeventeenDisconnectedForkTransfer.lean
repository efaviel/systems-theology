import DeckLocal.SeventeenDisconnectedForkMoment
import DeckLocal.SeventeenDisconnectedForkFactor
import DeckLocal.SeventeenDisconnectedMirror

/-! A fork transports to an arbitrary deck mate at one more than the
ceiling of half the order size whenever the source joint degree profile
is invariant under reversing all comparisons. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem symmetric_fork_transfer {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (fit : k≤n) (budget : (n+1)/2+1≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before)
    (sym : degreeProfile P.before=degreeProfile (reversePoset P).before) (hit : ForkHit P) : ForkHit Q := by
  have leaves := fork_leaf_count P hit
  obtain ⟨L,len,live,clear⟩ := symmetric_center_tag P (t:=2) (by decide) sym leaves
  have histogram := fork_deck_score P Q hd fit profile L live clear (by omega)
  have tells (R : CausalSet (Fin n)) [DecidableRel R.before] :
      ForkHit R ↔ 2∈(forkReps R.before).val.map (forkScore R.before) := Multiset.mem_map.symm
  exact (tells Q).mpr (histogram ▸ (tells P).mp hit)

theorem symmetric_fork_factor {n k : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (hd : SameDeck P.before Q.before k) (fit : k≤n) (budget : (n+1)/2+1≤k)
    (profile : degreeProfile P.before=degreeProfile Q.before)
    (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (fork : ForkRel ≃r restrict P.before S) :
    ∃ T,matchesCut False False Q.before T ∧ Nonempty (ForkRel ≃r restrict Q.before T) :=
  factor_of_fork_hit Q (symmetric_fork_transfer P Q hd fit budget profile sym (fork_hit_of_factor P cut fork))

theorem mirrored_fork {n k : ℕ} (P : CausalSet (Fin n)) [DecidableRel P.before]
    (hd : SameDeck P.before (reversePoset P).before k) (fit : k≤n) (budget : (n+1)/2+1≤k)
    (sym : degreeProfile P.before=degreeProfile (reversePoset P).before)
    {S : Set (Fin n)} (cut : matchesCut False False P.before S) (fork : ForkRel ≃r restrict P.before S) :
    ∃ T,matchesCut False False (reversePoset P).before T ∧ Nonempty (ForkRel ≃r restrict (reversePoset P).before T) :=
  symmetric_fork_factor P (reversePoset P) hd fit budget sym sym cut fork

#print axioms symmetric_fork_factor
#print axioms mirrored_fork

end DeckLocal.Seventeen
