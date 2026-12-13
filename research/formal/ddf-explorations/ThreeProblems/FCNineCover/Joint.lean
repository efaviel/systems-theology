import FCNineCover.LaneData
import FCNineCover.DegreeLane
import FCNineCover.Pairs
import FCNineCover.Cached

/-! # Cached degree and intersection counts for a single-block replacement -/

namespace ThreeProblems.FCNineCover

open ThreeProblems.FCExact.Catalogue

def pairNine : Invariant 9 := pair_invariant 9 nineWeight fun a b _ hb =>
  weights_correct ⟨a &&& b,Nat.and_lt_two_pow a hb⟩

def jointCode (A : List Nat) : Nat := degreeCode 9 A * 2^32 + pairCount nineWeight A

def guarded (test : Nat → Bool) (strong : Invariant 9) : Invariant 9 where
  value A := if test (jointCode A) then strong.value A else 0
  agrees := by
    intro A B ha hb e
    have d := (degreeInvariant 9).agrees ha hb e
    have p := pairNine.agrees ha hb e
    change degreeCode 9 A = degreeCode 9 B at d
    change pairCount nineWeight A = pairCount nineWeight B at p
    simp only [jointCode,d,p,strong.agrees ha hb e]
    rfl

def jointReplace (traces counts pairs g b : Nat) : Nat :=
  let degree := decodeDegrees (counts + degreeCol g - degreeCol b)
  let linear := pairs + 2*traceField traces g + nineWeight (b&&&b) + nineWeight (g&&&g) -
      (2*traceField traces b + 2*nineWeight (b&&&g))
  degree * 2^32 + linear

theorem jointReplace_eq (A : List Nat) (len : A.length ≤ 16) (all : A.all isFour)
    (g b : Nat) (hg : g∈fourBlocks) (hb : b∈A) :
    let traces := (A.map column9).sum
    let pairs := (A.map (traceField traces)).sum
    jointReplace traces (A.map degreeCol).sum pairs g b = jointCode (g::A.erase b) := by
  dsimp only
  have member : ∀ a∈A, a∈fourBlocks := fun a ha => isFour_mem (List.all_eq_true.mp all a ha)
  have cnt : (A.map (traceField (A.map column9).sum)).sum = pairCount nineWeight A := by
    apply congrArg List.sum
    apply List.map_congr_left
    exact fun a ha => packed_trace A len all a (member a ha)
  have small : ∀ a∈g::A.erase b, a<512 := by
    intro a ha
    rcases List.mem_cons.mp ha with rfl | h
    · exact four_small hg
    · exact four_small (member _ (List.mem_of_mem_erase h))
  have len' : (g::A.erase b).length ≤ 16 := by
    simp only [List.length_cons,List.length_erase_of_mem hb]
    have := List.length_pos_of_mem hb
    omega
  unfold jointReplace jointCode
  rw [← replace_column degreeCol A g b hb,decode_degrees _ small len',cnt,
    packed_trace A len all g hg,packed_trace A len all b (member _ hb),pair_replace _ _ _ _ hb]

def prepare (test : Nat → Bool) (strong : Invariant 9) (allowed : Nat → Bool)
    (keep : Array (List Nat)) (A : List Nat) : Nat → Nat → Bool :=
  if A.length ≤ 16 && A.all isFour then
    let traces := (A.map column9).sum
    let counts := (A.map degreeCol).sum
    let pairs := (A.map (traceField traces)).sum
    replaceBranch 9 allowed keep A fun g b =>
      if test (jointReplace traces counts pairs g b) then strong.value (g::A.erase b) else 0
  else branch 9 (guarded test strong).value allowed keep A

theorem prepare_eq (test : Nat → Bool) (strong : Invariant 9) (allowed : Nat → Bool)
    (keep : Array (List Nat)) (A : List Nat) (g : Nat) (hg : g∈fourBlocks) (w : Nat) :
    prepare test strong allowed keep A g w = branch 9 (guarded test strong).value allowed keep A g w := by
  unfold prepare
  split
  next ok =>
    obtain ⟨len,all⟩ := Bool.and_eq_true_iff.mp ok
    apply replaceBranch_eq
    intro hw
    rw [jointReplace_eq A (of_decide_eq_true len) all g w hg hw]
    rfl
  next _ => rfl

end ThreeProblems.FCNineCover
