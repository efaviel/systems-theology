import DeckLocal.IdealMinority
import DeckLocal.IdealRigidity

/-! The four-point deck distinguishes every order whose only possibly
incomparable principal ideals have at most one exclusive predecessor on one side. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem minority_reconstruct {n : ℕ} (P Q : CausalSet (Fin n))
    [DecidableRel P.before] [DecidableRel Q.before]
    (profile : degreeProfile P.before = degreeProfile Q.before)
    (deck : ∀ j ≤ 4, SameDeck P.before Q.before j) (c d : Fin n)
    (comp : ComparableOutside P.before c d) (single : SingleExclusive P.before c d) :
    Nonempty (P.before ≃r Q.before) := by
  classical
  obtain ⟨e,deg⟩ := Separation.degree_alignment _ _ profile
  let iso := pullIso e Q
  let R := pullOrder e Q
  have outgoing (x) : outDeg P.before x = outDeg R.before x :=
    (deg x).1.symm.trans (outDeg_congr iso x).symm
  have incoming (x) : inDeg P.before x = inDeg R.before x :=
    (deg x).2.symm.trans (inDeg_congr iso x).symm
  have fixed := fixed_of_margins outgoing incoming
  have outside (x y) (yc : y≠c) (yd : y≠d) : P.before x y ↔ R.before x y :=
    (fixed y (comp y yc yd) x).symm
  have rel : Nonempty (P.before ≃r R.before) := by
    rcases minority_alternatives outgoing incoming outside single with eqn | ⟨a,b,sq,sw,away⟩
    · exact ⟨⟨Equiv.refl _,fun {x y} => (eqn x y).symm⟩⟩
    rcases SmallWitness.switch_degreeColor_fourDeck_of_iso (to_switch sq sw away) iso deck with row | col
    · obtain ⟨ac,ad,_⟩ := sq.disjoint P.irrefl P.trans
      exact iso_by_swapping_rows sq (comparable_rows_agree sq comp) sw away
        (equal_ideals (comp a ac ad) row.2)
    · have pos := single_reverse_of_equal_degrees sq single col.2
      exact iso_from_zero_product P.irrefl P.trans sq (only_from_two_exclusive sq comp pos single)
        sw away (Or.inr col.1)
  obtain ⟨g⟩ := rel
  exact ⟨g.trans iso⟩

#print axioms minority_reconstruct

end DeckLocal.Ideal

