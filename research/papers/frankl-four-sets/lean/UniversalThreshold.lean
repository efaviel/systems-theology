import FourSetBridge

/-!
Conditional exact threshold for genuine four-uniform families. The inputs
are an FC criterion on incident counts and finite bounds on small orders.
-/

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Paper7.Transfer
open Paper7Threshold.Deletion

namespace Paper7Threshold.Universal

set_option maxHeartbeats 2000000

def Meets {n : ℕ} (G : Family (Fin n)) (j b : ℕ) : Prop :=
  ∀ A : Finset (Fin n), A.card = j → b ≤ touches G A

/-- Candidate density theorem on one through four labels. -/
def UniformFC : Prop :=
  ∀ n ≥ 14, ∀ G : Family (Fin n), FourUniform G →
    Meets G 1 7 → Meets G 2 (n-2) → Meets G 3 (n+3) → Meets G 4 (2*n-6) →
    ¬ HasDeficientExtension G

/-- A weaker criterion suffices if a fifth incident bound is needed. -/
def UniformFC5 : Prop :=
  ∀ n ≥ 14, ∀ G : Family (Fin n), FourUniform G →
    Meets G 1 7 → Meets G 2 (n-2) → Meets G 3 (n+3) → Meets G 4 (2*n-6) →
    Meets G 5 (2*n-2) → ¬ HasDeficientExtension G

theorem includeFive (h : UniformFC) : UniformFC5 :=
  fun n hn G hu h1 h2 h3 h4 _ => h n hn G hu h1 h2 h3 h4

def Cheap (n a b : ℕ) : Prop :=
  (a = 1 ∧ b < 7) ∨ (a = 2 ∧ b < n-2) ∨ (a = 3 ∧ b < n+3) ∨
  (a = 4 ∧ b < 2*n-6) ∨ (a = 5 ∧ b < 2*n-2)

theorem cheapDeletion (fc : UniformFC5) {n : ℕ} (hn : 14 ≤ n)
    {G : Family (Fin n)} (hu : FourUniform G) (hx : HasDeficientExtension G) :
    ∃ A : Finset (Fin n), Cheap n A.card (touches G A) := by
  by_contra h
  apply fc n hn G hu _ _ _ _ _ hx
  all_goals
    intro A ha
    by_contra bad
    exact h ⟨A, by unfold Cheap; omega⟩

/-- Every cheap deletion is paid for by the proposed threshold difference. -/
theorem extend {n a b : ℕ} (hn : 14 ≤ n) (bad : Cheap n a b)
    (h : fcFour n ≤ fcFour (n-a) + b)
    (old : excess (n-a) ≤ targetE (n-a)) : excess n ≤ targetE n := by
  rw [signed_offset] at old ⊢
  have hi := offset_eq n
  have lo := offset_eq (n-a)
  have ha : a ≤ n := by unfold Cheap at bad; omega
  have sq : n^2 = (n-a)^2 + 2*a*(n-a) + a^2 := by
    calc
      _ = (n-a+a)^2 := congrArg (fun x : ℕ => x^2) (Nat.sub_add_cancel ha).symm
      _ = _ := by ring
  unfold targetE at old ⊢
  rcases bad with ⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩|⟨rfl,b⟩ <;> omega

theorem propagate13 (fc : UniformFC5) (early : ∀ n ≤ 13, excess n ≤ targetE n) :
    ∀ n, excess n ≤ targetE n := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : n ≤ 13
    · exact early n h
    obtain ⟨G,hu,hx,hm⟩ := maximum n
    obtain ⟨A,bad⟩ := cheapDeletion fc (by omega) hu hx
    have small := restriction hu hx A
    rw [← hm] at small
    exact extend (by omega) bad small (ih (n-A.card) (by unfold Cheap at bad; omega))

/-- The single numerical inequality is both necessary and sufficient. -/
theorem window5 (fc : UniformFC5) : Proposed ↔
    fcFour 10 + fcFour 11 + fcFour 12 + fcFour 13 ≤ 109 :=
  FourSetBridge.fourValueTest (by decide : 8 ≤ 13) (propagate13 fc)

theorem window (fc : UniformFC) : Proposed ↔
    fcFour 10 + fcFour 11 + fcFour 12 + fcFour 13 ≤ 109 :=
  window5 (includeFive fc)

def Seeds : Prop :=
  fcFour 5 = 5 ∧ fcFour 6 = 7 ∧ fcFour 7 = 10 ∧ fcFour 8 = 12 ∧ fcFour 9 = 16 ∧
  fcFour 10 = 20 ∧ fcFour 11 = 25 ∧ fcFour 12 = 29 ∧ fcFour 13 = 35

def LastFour : Prop :=
  fcFour 10 ≤ 20 ∧ fcFour 11 ≤ 25 ∧ fcFour 12 ≤ 29 ∧ fcFour 13 ≤ 35

def formula (n : ℕ) : ℕ :=
  (n*(n-3) + (if n%4 = 0 then 8 else if n%4 = 3 then 12 else 10))/4

/-- Sharp asserts the specified value is the global upper bound in the
    residue class and equality holds exactly from the given index on. -/
structure Conclusion : Prop where
  exactCount : ∀ n ≥ 5, fcFour n = formula n
  residueZero : Sharp 0 8 8
  residueOne : Sharp 1 10 5
  residueTwo : Sharp 2 10 6
  residueThree : Sharp 3 12 7
  leastStart : ∀ M, (∀ n, M ≤ n → ExactStep n) ↔ 5 ≤ M

theorem fromProposed (h : Proposed) : Conclusion := by
  refine ⟨?_, h 0, h 1, h 2, h 3, proposed_cutoff h⟩
  intro n hn
  have up : offset n ≤ Deletion.target n :=
    (h ⟨n%4, Nat.mod_lt _ (by decide)⟩).upper n rfl
  have lo := target_lower n hn
  have eq := offset_eq n
  have sq : n^2 = n*(n-3) + 3*n := by
    calc
      _ = n*(n-3+3) := by rw [Nat.sub_add_cancel (show 3 ≤ n by omega),pow_two]
      _ = _ := by ring
  change fcFour n = (n*(n-3) + Deletion.target n)/4
  omega

theorem criterion5 (fc : UniformFC5)
    (sum : fcFour 10 + fcFour 11 + fcFour 12 + fcFour 13 ≤ 109) : Conclusion :=
  fromProposed ((window5 fc).mpr sum)

theorem criterion (fc : UniformFC)
    (sum : fcFour 10 + fcFour 11 + fcFour 12 + fcFour 13 ≤ 109) : Conclusion :=
  criterion5 (includeFive fc) sum

theorem fromLastFour (fc : UniformFC) (seed : LastFour) : Conclusion :=
  criterion fc (by unfold LastFour at seed; omega)

theorem fromSeeds (fc : UniformFC) (seed : Seeds) : Conclusion :=
  criterion fc (by unfold Seeds at seed; omega)

theorem fromSeeds5 (fc : UniformFC5) (seed : Seeds) : Conclusion :=
  criterion5 fc (by unfold Seeds at seed; omega)

#print axioms cheapDeletion
#print axioms extend
#print axioms propagate13
#print axioms window
#print axioms window5
#print axioms criterion
#print axioms criterion5
#print axioms fromLastFour
#print axioms fromSeeds
#print axioms fromSeeds5

end Paper7Threshold.Universal
