import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
Explicit strict separators at five through eight labels and the ordered lift
to nine. The finite tests are evaluated inside Lean's kernel. Masks represent
the binary subset of Fin n, indexed at zero. The six, seven, and eight data
are the small tail data also used privately in the imported DDF module.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

namespace PaperSeven.Lifting

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

def blocks (n : ℕ) (rows : List ℕ) : Family (Fin n) :=
  (rows.map fun b => (Finset.univ : Finset (Fin n)).filter fun i => b.testBit i.val).toFinset

def pointTest {n : ℕ} (i : Fin n) (basis : Family (Fin n)) : Family (Fin n) :=
  Finset.univ.filter fun y => i ∉ y ∨ ∃ b ∈ basis, b ⊆ y

def costs {n : ℕ} (ms : List ℕ) (i : Fin n) := ms[i.val]?.getD 0

theorem pointTest_stable {n : ℕ} (G : Family (Fin n)) (i : Fin n)
    (basis : Family (Fin n)) (cover : ∀ g ∈ G, i ∈ g → ∃ b ∈ basis, b ⊆ g) :
    StableTest G (pointTest i basis) := by
  have mem (y : Finset (Fin n)) :
      y ∈ pointTest i basis ↔ i ∉ y ∨ ∃ b ∈ basis, b ⊆ y := by simp [pointTest]
  have sub : G ⊆ pointTest i basis := by
    intro y hy
    rw [mem]
    by_cases hi : i ∈ y
    · exact .inr (cover y hy hi)
    · exact .inl hi
  have closed : ∀ y ∈ pointTest i basis, ∀ z ∈ pointTest i basis,
      y ∪ z ∈ pointTest i basis := by
    intro y hy z hz
    rw [mem] at hy hz ⊢
    rcases hy with hy | ⟨b, hb, byb⟩
    · rcases hz with hz | ⟨b, hb, bzb⟩
      · exact .inl (by simp [hy, hz])
      · exact .inr ⟨b, hb, bzb.trans Finset.subset_union_right⟩
    · exact .inr ⟨b, hb, byb.trans Finset.subset_union_left⟩
  exact ⟨closed, fun y hy z hz => closed y hy z (sub hz)⟩

theorem certify {n m : ℕ} (G : Family (Fin n)) (basis : Fin n → Family (Fin n))
    (ms : List ℕ) (size : G.card = m) (uniform : FourUniform G)
    (cover : ∀ i, ∀ g ∈ G, i ∈ g → ∃ b ∈ basis i, b ⊆ g)
    (margins : ∀ x, ∑ i, (costs ms i : ℤ) * frequencyRow (pointTest i (basis i)) x < 0) :
    NonFCSize n m :=
  ⟨G, uniform, size, n, fun i => pointTest i (basis i), costs ms,
    fun i => pointTest_stable _ _ _ (cover i), margins⟩

theorem seed5 : NonFCSize 5 4 := by
  let G := blocks 5 [30, 29, 27, 23]
  apply certify G (fun i => G.filter (i ∈ ·)) [2, 2, 2, 2, 3]
  · decide +kernel
  · unfold FourUniform
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem seed6 : NonFCSize 6 6 := by
  let G := blocks 6 [15, 23, 27, 39, 43, 53]
  apply certify G (fun i => G.filter (i ∈ ·)) [752, 545, 395, 267, 256, 256]
  · decide +kernel
  · unfold FourUniform
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem seed7 : NonFCSize 7 9 := by
  let G := blocks 7 [15, 23, 27, 39, 43, 71, 75, 51, 83]
  apply certify G (fun i => G.filter (i ∈ ·)) [1141, 1141, 257, 257, 257, 154, 154]
  · decide +kernel
  · unfold FourUniform
    decide +kernel
  · decide +kernel
  · decide +kernel

def basis8 (i : Fin 8) : Family (Fin 8) := blocks 8 <| match i.val with
  | 0 => [201,209,225]
  | 1 => [202,210,226]
  | 2 => [204,212,228]
  | 3 => [201,202,204,232]
  | 4 => [209,210,212,240]
  | 5 => [224]
  | 6 => [192]
  | _ => [200,208,224]

theorem seed8 : NonFCSize 8 11 := by
  let G := blocks 8 [201,202,204,209,210,212,225,226,228,232,240]
  apply certify G basis8 [24,24,24,592,592,629,7212,7212]
  · decide +kernel
  · unfold FourUniform
    decide +kernel
  · decide +kernel
  · decide +kernel

theorem liftWitness {n m : ℕ} (h : NonFCSize n m) : NonFCSize (n+4) (m+2*n+1) := by
  obtain ⟨G, hu, hs, hc⟩ := h
  obtain ⟨u,s,_⟩ := frankl_nonFC4_prepend_four_recurrence G hu hs
    ((poonen_nonFC_iff_strict_separator G).mpr hc)
  exact ⟨prependFour G, u, s, prepend_four_lifts_strict_separator hc⟩

theorem seed9 : NonFCSize 9 15 := liftWitness seed5

theorem genuineExtension {n m : ℕ} (h : NonFCSize n m) :
    ∃ G : Family (Fin n), FourUniform G ∧ G.card = m ∧ HasDeficientExtension G := by
  obtain ⟨G, hu, hs, hc⟩ := h
  exact ⟨G, hu, hs, (deficient_extension_iff_strict_separator G).mpr hc⟩

theorem threshold {n m : ℕ} (h : NonFCSize n m) : m + 1 ≤ fcFour n := by
  obtain ⟨G, hu, hs, hc⟩ := genuineExtension h
  exact Nat.succ_le_of_lt (Nat.lt_of_not_ge (fun bad =>
    (fc_four_forcing_threshold n m).mp bad G hu hs.ge hc))

theorem smallLower :
    5 ≤ fcFour 5 ∧ 7 ≤ fcFour 6 ∧ 10 ≤ fcFour 7 ∧ 12 ≤ fcFour 8 ∧ 16 ≤ fcFour 9 :=
  ⟨threshold seed5, threshold seed6, threshold seed7, threshold seed8, threshold seed9⟩

#print axioms pointTest_stable
#print axioms seed5
#print axioms seed6
#print axioms seed7
#print axioms seed8
#print axioms liftWitness
#print axioms seed9
#print axioms genuineExtension
#print axioms threshold
#print axioms smallLower

end PaperSeven.Lifting
