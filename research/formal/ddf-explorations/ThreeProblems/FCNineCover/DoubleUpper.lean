import FCNineCover.OrbitBridge
import FCNineCover.DoubleRoots
import FCNineCover.Leaf
import FCDeletePair.Normal
import FCExact.Consequences
import FCExact.NineLower

/-! # Reduction of the sharp nine-point threshold to the checked pair classes -/

namespace ThreeProblems.FCNineCover.Double

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact ThreeProblems.FCSearch.Augment
open ThreeProblems.FCDeletePair

private theorem charted8 {k : Nat} {C Y : Family (Fin 7)} (lo : 9≤k) (hi : k≤11)
    (row : Covered (restore C Y) (baseRows k).toList) : Charted cores marks C Y := by
  interval_cases k
  · exact charts_of_check chart9 row
  · exact charts_of_check chart10 row
  · exact charts_of_check chart11 row

theorem upper_from_pair_checks (markDone : NumRange (fun i => markOK i=true) 0 350)
    (moveDone : NumRange (fun i => transportsOK i=true) 0 350)
    (completeCores : ∀ (i j : Fin cores.size) (p : Equiv.Perm (Fin 7)),
      rename p (unpack 7 cores[i]) = unpack 7 cores[j] →
      i=j ∧ ∃ w ∈ groups[i.val]?.getD #[], ∃ hv : valid 7 w, permutation hv=p)
    (safe : SolvedPairs) (upper : Covers 8 12 [])
    (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList) : Covers 9 16 [] := by
  apply no16_of_double (fun k => (baseRows k).toList) upper cov
  intro k l C Y X W low order high _ _ _ uw rk rl size bound hY hX
  have s := safe_from_charts (charted8 (by omega) high hY) (charted8 low (by omega) hX)
    (by omega) (by omega) (joined_safe markDone moveDone completeCores safe)
  apply s W uw size
  simpa only [rl] using bound

theorem value_from_covers (h : Covers 9 16 []) : fcFour 9=16 :=
  Nat.le_antisymm (empty_covers_upper h) nine_lower

end ThreeProblems.FCNineCover.Double

