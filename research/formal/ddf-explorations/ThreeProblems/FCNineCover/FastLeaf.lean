import FCNineCover.DoubleCutsCore
import FCNineCover.FastEight

/-! The packed degree computation for deletion witness replay. -/

namespace ThreeProblems.FCNineCover.Double

set_option maxHeartbeats 4000000
set_option maxRecDepth 65536

open ThreeProblems.FCDeficit

def fastLeaf (A : List Nat) (w : Nat) : Bool :=
  if 8≤w then leaf stock A w else
    let B:=dropRow A (w%8)
    decide (9≤B.length) && decide (B.length≤11) && rowGood B &&
      !stock B.length false (fastDegree8 B)

theorem leaf_of_fast (A : List Nat) (w : Nat) (h : fastLeaf A w) : leaf stock A w := by
  by_cases mode : 8≤w
  · simpa only [fastLeaf,ite_eq_left mode] using h
  · let B:=dropRow A (w%8)
    simp only [fastLeaf,ite_eq_right mode] at h
    change (decide (9≤B.length) && decide (B.length≤11) && rowGood B &&
      !stock B.length false (fastDegree8 B))=true at h
    obtain ⟨all,missing⟩ := Bool.and_eq_true_iff.mp h
    obtain ⟨bounds,good⟩ := Bool.and_eq_true_iff.mp all
    have upper : B.length≤11 := of_decide_eq_true (Bool.and_eq_true_iff.mp bounds).2
    have sm (a : Nat) (ha : a∈B) : a<256 := by
      have e := List.all_eq_true.mp (Bool.and_eq_true_iff.mp good).2 a ha
      exact of_decide_eq_true (Bool.and_eq_true_iff.mp e).1
    rw [fastDegree8_eq B sm (by omega)] at missing
    simp only [leaf,mode,decide_false]
    exact Bool.and_eq_true_iff.mpr ⟨all,missing⟩

def fastWord (i w : Nat) : Bool :=
  (pairAt i).any fun pair =>
    (marks[pair.1]?).any fun m =>
      let C := m.blocks cores
      small7 C && small7 m.marked && small7 pair.2 &&
        fastLeaf (pairRow C m.marked pair.2 (edgeList (w/16))) (w%16)

theorem word_of_fast (i w : Nat) (h : fastWord i w) : wordCheck i w := by
  cases hp : pairAt i with
  | none => simp [fastWord,hp] at h
  | some p =>
    cases hm : marks[p.1]? with
    | none => simp [fastWord,hp,hm] at h
    | some m =>
      simp only [fastWord,hp,Option.any_some,hm] at h
      simp only [wordCheck,hp,Option.any_some,hm]
      obtain ⟨small,passed⟩ := Bool.and_eq_true_iff.mp h
      exact Bool.and_eq_true_iff.mpr ⟨small,leaf_of_fast _ _ passed⟩

theorem words_of_fast {i : Nat} {xs : List Nat} (h : xs.all (fastWord i)) :
    xs.all (wordCheck i) := List.all_eq_true.mpr fun w hw =>
  word_of_fast i w (List.all_eq_true.mp h w hw)

end ThreeProblems.FCNineCover.Double


