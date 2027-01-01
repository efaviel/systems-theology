import Paper7Deletion
import BySize

/-!
A bridge from deletion of labels in genuine four-uniform families to the
order-sensitive transfer. The only combinatorial premise of the two
recurrence theorems is the displayed bound on incident members.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open PaperSeven.Lifting
open Paper7.Transfer
open Paper7Threshold.Deletion

namespace Paper7Threshold.FourSetBridge

set_option maxRecDepth 32768
set_option maxHeartbeats 2000000

/-- Prefix 123 and no internal four-set. Each old point extends 123. -/
theorem three (n : ℕ) : fcFour n + n ≤ fcFour (n+3) := by
  let C := blocks 3 [7]
  let I := blocks 3 []
  let basis (i : Fin 3) := (C ∪ I).filter (i ∈ ·)
  have sep : HasStrictSeparator (C ∪ I) := by
    refine ⟨3,fun i => pointTest i (basis i),costs [1,1,1],
      fun i => pointTest_stable _ _ _ ?_, ?_⟩
    · intro g hg gi
      exact ⟨g,Finset.mem_filter.mpr ⟨hg,gi⟩,le_rfl⟩
    · decide +kernel
  have h := Deletion.lift C I (by decide +kernel) (by unfold FourUniform; decide +kernel) sep n
  rw [show C.card = 1 by decide +kernel, show I.card = 0 by decide +kernel] at h
  simpa using h

theorem lift3 (n : ℕ) : excess n - 2*(n:ℤ) ≤ excess (n+3) := by
  have h : (fcFour n : ℤ) + (n : ℤ) ≤ (fcFour (n+3) : ℤ) := by exact_mod_cast three n
  unfold excess
  push_cast
  linarith

/-- For order n, delete a labels meeting b members. The last five lines
    express the two path costs without division or truncated subtraction. -/
def Incident (c1 c3 n a b : ℕ) : Prop :=
  (a = 4 ∧ b ≤ 2*(n-4)+1) ∨
  (a = 6 ∧ b ≤ 3*(n-6)+2) ∨
  (a = 8 ∧ b ≤ 4*(n-8)+1) ∨
  (a = 1 ∧ 2*b + 2 ≤ c1) ∨
  (a = 3 ∧ 2*b + 9 ≤ 2*n + c3) ∨
  (a = 5 ∧ 2*b + 20 ≤ 4*n + c1) ∨
  (a = 7 ∧ 2*b + 35 ≤ 6*n + c3) ∨
  (a = 9 ∧ 2*b + 54 ≤ 8*n + c1)

/-- No extremal count or excess occurs in this hypothesis. -/
def DeletionBound (c1 c3 : ℕ) : Prop :=
  ∀ n ≥ 9, ∀ G : Family (Fin n), FourUniform G → HasDeficientExtension G →
    ∃ A : Finset (Fin n), Incident c1 c3 n A.card (touches G A)

theorem pathDeletes {c1 c3 : ℕ} (del : DeletionBound c1 c3) :
    PathDeletes excess c1 c3 := by
  intro n hn
  obtain ⟨G,hu,hx,hm⟩ := maximum n
  obtain ⟨A,c⟩ := del n hn G hu hx
  have le := restriction hu hx A
  rw [← hm] at le
  have hi := offset_eq n
  have lo := offset_eq (n-A.card)
  have sq (a : ℕ) (ha : a ≤ n) : n^2 = (n-a)^2 + 2*a*(n-a) + a^2 := by
    calc
      _ = (n-a+a)^2 := congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel ha).symm
      _ = _ := by ring
  rw [signed_offset,signed_offset,signed_offset]
  rcases c with ⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩|⟨a,b⟩ <;>
    rw [a] at le lo
  · left
    have := sq 4 (by omega)
    omega
  · right
    left
    have := sq 6 (by omega)
    omega
  · left
    have := sq 8 (by omega)
    have up : offset (n-8) ≤ offset (n-4) := offset_mono (by omega) (by omega)
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨n-1,by omega,by omega,?_⟩))
    rw [signed_offset]
    have := sq 1 (by omega)
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨n-3,by omega,by omega,?_⟩))
    rw [signed_offset]
    have := sq 3 (by omega)
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨n-5,by omega,by omega,?_⟩))
    rw [signed_offset]
    have := sq 5 (by omega)
    omega
  · refine Or.inr (Or.inr (Or.inr ⟨n-7,by omega,by omega,?_⟩))
    rw [signed_offset]
    have := sq 7 (by omega)
    omega
  · refine Or.inr (Or.inr (Or.inl ⟨n-9,by omega,by omega,?_⟩))
    rw [signed_offset]
    have := sq 9 (by omega)
    omega

private theorem fromExcess {n : ℕ} (hn : 4 ≤ n)
    (eq : excess n = excess (n-4)) : fcFour n = fcFour (n-4) + 2*n - 7 := by
  rw [signed_offset,signed_offset] at eq
  have s := (exactStep_iff (n-4)).mpr (by rw [Nat.sub_add_cancel hn]; omega)
  unfold ExactStep at s
  rw [Nat.sub_add_cancel hn] at s
  omega

theorem recurrence48 (del : DeletionBound 30 31) {n : ℕ} (hn : 48 ≤ n) :
    fcFour n = fcFour (n-4) + 2*n - 7 := by
  exact fromExcess (by omega)
    (bound48 lift4 lift6 lift3 lift1 (pathDeletes del) (actualCompat fcFour) hn)

theorem recurrence51 (del : DeletionBound 32 33) {n : ℕ} (hn : 51 ≤ n) :
    fcFour n = fcFour (n-4) + 2*n - 7 := by
  exact fromExcess (by omega)
    (bound51 lift4 lift6 lift3 lift1 (pathDeletes del) (actualCompat fcFour) hn)

theorem firstFailure30 (del : DeletionBound 30 31) {n : ℕ}
    (fail : targetE n < excess n) (prior : ∀ t < n, excess t ≤ targetE t) : n ≤ 30 := by
  by_contra h
  exact (not_le_of_gt fail) (propagation30 (pathDeletes del) (fun t ht => prior t (by omega)) n)

theorem firstFailure32 (del : DeletionBound 32 33) {n : ℕ}
    (fail : targetE n < excess n) (prior : ∀ t < n, excess t ≤ targetE t) : n ≤ 32 := by
  by_contra h
  exact (not_le_of_gt fail) (propagation32 (pathDeletes del) (fun t ht => prior t (by omega)) n)


private theorem targetEq (n : ℕ) : targetE n = (Deletion.target n : ℤ) := by
  unfold targetE Deletion.target candidate
  split_ifs <;> norm_num

/-- Four consecutive values at the end of the propagation range suffice. -/
theorem fourValueTest {N : ℕ} (hn : 8 ≤ N)
    (up : (∀ n ≤ N, excess n ≤ targetE n) → ∀ n, excess n ≤ targetE n) :
    Proposed ↔ total (N-3) ≤ (N-3)^2 + 9 := by
  constructor
  · exact fun h => h.cofinal.all _
  intro check
  let m := N-3
  have last : ∀ t, m ≤ t → t ≤ N → offset t ≤ Deletion.target t := by
    have b : total m ≤ m^2 + 9 := check
    have idn := window_identity m
    have sum := four_targets m
    have a0 := target_lower m (by unfold m; omega)
    have a1 := target_lower (m+1) (by unfold m; omega)
    have a2 := target_lower (m+2) (by unfold m; omega)
    have a3 := target_lower (m+3) (by unfold m; omega)
    intro t lo hi
    have cases : t = m ∨ t = m+1 ∨ t = m+2 ∨ t = m+3 := by unfold m at *; omega
    rcases cases with rfl|rfl|rfl|rfl <;> omega
  have bound : ∀ t, offset t ≤ Deletion.target t := by
    have small : ∀ k ≤ N, excess k ≤ targetE k := by
      intro k hk
      let t := N - (N-k)%4
      have same : k%4 = t%4 := by unfold t; omega
      have mono : offset k ≤ offset t := offset_mono same (by unfold t; omega)
      have high := last t (by unfold t m; omega) (by unfold t; omega)
      have e : targetE k = targetE t := by unfold targetE; rw [same]
      rw [signed_offset, e, targetEq]
      omega
    intro t
    have h := up small t
    rw [signed_offset, targetEq] at h
    omega
  apply proposed_iff.mpr
  intro n
  refine ⟨n,le_rfl,?_⟩
  have h0 := bound n
  have h1 := bound (n+1)
  have h2 := bound (n+2)
  have h3 := bound (n+3)
  have e := window_identity n
  have s := four_targets n
  omega

theorem test30 (del : DeletionBound 30 31) : Proposed ↔
    fcFour 27 + fcFour 28 + fcFour 29 + fcFour 30 ≤ 738 :=
  fourValueTest (by decide : 8 ≤ 30) (propagation30 (pathDeletes del))

theorem test32 (del : DeletionBound 32 33) : Proposed ↔
    fcFour 29 + fcFour 30 + fcFour 31 + fcFour 32 ≤ 850 :=
  fourValueTest (by decide : 8 ≤ 32) (propagation32 (pathDeletes del))

#print axioms test30
#print axioms test32

#print axioms three
#print axioms lift3
#print axioms pathDeletes
#print axioms recurrence48
#print axioms recurrence51
#print axioms firstFailure30
#print axioms firstFailure32

end Paper7Threshold.FourSetBridge
