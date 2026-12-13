import FCNineCover.LeafKeys
import FCNineCover.DoubleRows
import FCNineCover.DoubleData
import FCNineCover.CutData
import FCDeficit.Basic

/-! # From a stored deletion word to an obstruction for its pair graph -/

namespace ThreeProblems.FCNineCover.Double

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCDeficit ThreeProblems.FCDeletePair

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

def small7 (r : List Nat) : Bool := r.all fun a => decide (a<128)

private theorem small7_spec {r : List Nat} (h : small7 r) : ∀ a∈r, a<128 :=
  fun a ha => of_decide_eq_true (List.all_eq_true.mp h a ha)

private theorem edge_small (u : Nat) : ∀ a∈edgeList u, a<128 := by
  intro a ha
  obtain ⟨j,_,rfl⟩ := List.mem_map.mp ha
  exact (show ∀ z : Fin 21, edgeMask z<128 from by decide +kernel) j

def wordCheck (i w : Nat) : Bool :=
  (pairAt i).any fun pair =>
    (marks[pair.1]?).any fun m =>
      let C := m.blocks cores
      small7 C && small7 m.marked && small7 pair.2 &&
        leaf stock (pairRow C m.marked pair.2 (edgeList (w/16))) (w%16)

theorem wordCheck_sound
    (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList)
    {i j w : Nat} {X : List Nat} {m : Mark}
    (hi : pairAt i = some (j,X)) (hm : marks[j]? = some m)
    (ok : wordCheck i w) :
    ¬HasDeficientExtension (pairFamily (unpack 7 (m.blocks cores)) (unpack 7 m.marked)
      (unpack 7 X) (chosen (w/16))) := by
  unfold wordCheck at ok
  rw [hi] at ok
  change (marks[j]?).any _ = true at ok
  rw [hm] at ok
  obtain ⟨h₁,verified⟩ := Bool.and_eq_true_iff.mp ok
  obtain ⟨h₂,sx⟩ := Bool.and_eq_true_iff.mp h₁
  obtain ⟨sc,sy⟩ := Bool.and_eq_true_iff.mp h₂
  have c := small7_spec sc
  have y := small7_spec sy
  have x := small7_spec sx
  have q := edge_small (w/16)
  have no := leaf_sound stock stock_seen cov _ (w%16) (pairRow_small c y x q) verified
  rwa [unpack_pairRow c y x q] at no

def ValidWords (i : Nat) : Prop := (cutWords i).toList.all (wordCheck i) = true

theorem cut_mem_sound_of_checks
    (checked : ∀ i, i<7955 → ValidWords i)
    (cov : ∀ k, 9≤k → k≤11 → Covers 8 k (baseRows k).toList)
    {i j : Nat} {X : List Nat} {m : Mark} (range : i<7955)
    (hi : pairAt i = some (j,X)) (hm : marks[j]? = some m)
    (u : Nat) (ok : cut i u) :
    ¬HasDeficientExtension (pairFamily (unpack 7 (m.blocks cores)) (unpack 7 m.marked)
      (unpack 7 X) (chosen u)) := by
  obtain ⟨w,hw,rfl⟩ := cut_word ok
  exact wordCheck_sound cov hi hm (List.all_eq_true.mp (checked i range) w (by simpa using hw))

end ThreeProblems.FCNineCover.Double

