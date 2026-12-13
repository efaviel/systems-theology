import FCDeficit.Block0
import FCDeficit.Block1
import FCDeficit.Block2
import FCDeficit.Block3
import FCDeficit.Block4
import FCDeficit.Block5
import FCDeficit.Block6
import FCDeficit.Block7

/-! All normalized pair classes satisfy the exhaustive two-mark edge scan. -/

namespace ThreeProblems.FCDeficit.Coverage

open Dispatch

theorem all_roots : window 0 7955 = true :=
  (concat_windows (concat_windows (concat_windows Block0.checked Block1.checked) (concat_windows Block2.checked Block3.checked)) (concat_windows (concat_windows Block4.checked Block5.checked) (concat_windows Block6.checked Block7.checked)))

theorem checked (i : Nat) (hi : i < 7955) : checkAt i = true :=
  within_window all_roots (Nat.zero_le _) hi

theorem safe {i m : Nat} {X : List Nat} {mark : FCNineCover.Double.Mark} (hi : i<7955)
    (hp : FCNineCover.Double.pairAt i=some (m,X)) (hm : FCNineCover.Double.marks[m]?=some mark)
    (sound : ∀ u, FCNineCover.Double.cut i u=true →
      ¬DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny.HasDeficientExtension
        (FCDeletePair.pairFamily (FCExact.Catalogue.unpack 7 (mark.blocks FCNineCover.Double.cores))
          (FCExact.Catalogue.unpack 7 mark.marked) (FCExact.Catalogue.unpack 7 X) (chosen u))) :
    Safe (FCExact.Catalogue.unpack 7 (mark.blocks FCNineCover.Double.cores))
      (FCExact.Catalogue.unpack 7 mark.marked) (FCExact.Catalogue.unpack 7 X) :=
  safe_at checked hi hp hm sound

#print axioms checked
#print axioms safe

end ThreeProblems.FCDeficit.Coverage
