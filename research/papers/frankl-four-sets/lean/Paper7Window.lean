import Paper7Threshold
import TailSeeds

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

namespace Paper7Threshold

/-!
The four consecutive thresholds encode every increment, including its position.
The first difference of their sum minus n squared is the lift slack at n.
-/

noncomputable def total (n : ℕ) : ℕ :=
  fcFour n + fcFour (n+1) + fcFour (n+2) + fcFour (n+3)

def CofinalCap (C : ℕ) : Prop := ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ total n ≤ n^2 + C

theorem window_identity (n : ℕ) :
    4*(total n + 1) = 4*n^2 + offset n + offset (n+1) + offset (n+2) + offset (n+3) := by
  have a := offset_eq n
  have b := offset_eq (n+1)
  have c := offset_eq (n+2)
  have d := offset_eq (n+3)
  unfold total
  linarith

theorem window_step (n : ℕ) :
    total (n+1) = total n + 2*n + 1 +
      (fcFour (n+4) - (fcFour n + 2*n + 1)) := by
  have h := frankl_fc_four_threshold_recurrence n
  change fcFour (n+1) + fcFour (n+2) + fcFour (n+3) + fcFour (n+4) =
    fcFour n + fcFour (n+1) + fcFour (n+2) + fcFour (n+3) + 2*n + 1 + _
  omega

theorem window_mono {n m : ℕ} (h : n ≤ m) : total n + m^2 ≤ total m + n^2 := by
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le h
  induction k with
  | zero => simp
  | succ k ih =>
    have eq := window_step (n+k)
    have sq : (n+k+1)^2 = (n+k)^2 + 2*(n+k) + 1 := by ring
    rw [← Nat.add_assoc]
    omega

theorem CofinalCap.all {C : ℕ} (h : CofinalCap C) (n : ℕ) : total n ≤ n^2 + C := by
  obtain ⟨m,hm,b⟩ := h n
  have := window_mono hm
  omega

theorem cofinal_of_permanent {M : ℕ} (h : ∀ n, M ≤ n → ExactStep n) :
    CofinalCap (total M - M^2) := by
  intro N
  refine ⟨M+N, by omega, ?_⟩
  induction N with
  | zero => simp only [Nat.add_zero]; omega
  | succ N ih =>
    have eq := window_step (M+N)
    have step := h (M+N) (by omega)
    unfold ExactStep at step
    have sq : (M+N+1)^2 = (M+N)^2 + 2*(M+N) + 1 := by ring
    rw [← Nat.add_assoc]
    omega

theorem bounded_iff_permanent :
    (∃ C, Uniform C) ↔ ∃ M : ℕ, ∀ n, M ≤ n → ExactStep n := by
  constructor
  · rintro ⟨C,h⟩
    obtain ⟨_,_,_,M,hm⟩ := stabilization h
    exact ⟨M,(hm M).mpr le_rfl⟩
  · rintro ⟨M,h⟩
    refine ⟨4*(total M - M^2 + 1), (uniform_iff _).mpr ?_⟩
    intro n
    have eq := window_identity n
    have b := (cofinal_of_permanent h).all n
    omega

theorem window_lower (n : ℕ) (hn : 5 ≤ n) : n^2 + 9 ≤ total n := by
  obtain ⟨h5,h6,h7,h8,_⟩ := PaperSeven.Lifting.smallLower
  have b : 34 ≤ total 5 := by change 34 ≤ fcFour 5 + fcFour 6 + fcFour 7 + fcFour 8; omega
  have := window_mono hn
  omega

theorem CofinalCap.exactSteps (h : CofinalCap 9) (n : ℕ) (hn : 5 ≤ n) : ExactStep n := by
  have eq := window_step n
  have cap := h.all (n+1)
  have lo := window_lower n hn
  have recn := frankl_fc_four_threshold_recurrence n
  have sq : (n+1)^2 = n^2 + 2*n + 1 := by ring
  unfold ExactStep
  omega

theorem CofinalCap.seeds (h : CofinalCap 9) :
    offset 5 = 10 ∧ offset 6 = 10 ∧ offset 7 = 12 ∧ offset 8 = 8 := by
  obtain ⟨h5,h6,h7,h8,_⟩ := PaperSeven.Lifting.smallLower
  have cap : fcFour 5 + fcFour 6 + fcFour 7 + fcFour 8 ≤ 34 := h.all 5
  unfold offset
  norm_num
  omega

/-- The four proposed offsets, indexed by the residue of the label count. -/
def candidate (r : Fin 4) : ℕ := if r.val = 0 then 8 else if r.val = 3 then 12 else 10

def firstCandidate (r : Fin 4) : ℕ := if r.val = 0 then 8 else 4 + r.val

def Proposed : Prop := ∀ r : Fin 4, Sharp r (candidate r) (firstCandidate r)

theorem pre_five (n : ℕ) (hn : n < 5) : offset n < 8 := by
  unfold offset
  by_cases h : n < 4
  · rw [fcFour_of_lt_four h]
    interval_cases n <;> decide
  · have eq : n = 4 := by omega
    subst n
    rw [fcFour_four]
    decide

theorem CofinalCap.proposed (h : CofinalCap 9) : Proposed := by
  intro r
  have first : 5 ≤ firstCandidate r ∧ firstCandidate r ≤ 8 ∧
      firstCandidate r % 4 = r.val ∧ 8 ≤ candidate r := by
    fin_cases r <;> decide
  obtain ⟨lo,hi,res,lb⟩ := first
  have seed : offset (firstCandidate r) = candidate r := by
    obtain ⟨a,b,c,d⟩ := h.seeds
    fin_cases r
    · exact d
    · exact a
    · exact b
    · exact c
  have same (n : ℕ) (hn : n % 4 = r.val) (le : firstCandidate r ≤ n) :
      offset n = candidate r := by
    obtain ⟨k,rfl⟩ : ∃ k, n = firstCandidate r + 4*k :=
      ⟨n/4 - firstCandidate r/4, by omega⟩
    clear le hn
    induction k with
    | zero => simpa using seed
    | succ k ih =>
      rw [Nat.mul_succ, ← Nat.add_assoc,
        (exactStep_iff _).mp (h.exactSteps _ (by omega))]
      exact ih
  refine ⟨res, ?_, ?_⟩
  · intro n hn
    by_cases after : firstCandidate r ≤ n
    · exact le_of_eq (same n hn after)
    · have := pre_five n (by omega)
      omega
  · intro n hn
    refine ⟨?_, same n hn⟩
    intro eq
    by_contra bad
    have := pre_five n (by omega)
    omega

theorem Proposed.cofinal (h : Proposed) : CofinalCap 9 := by
  have e (n : ℕ) (hn : 5 ≤ n) : ExactStep n := by
    let r : Fin 4 := ⟨n%4, Nat.mod_lt _ (by decide)⟩
    have hr : n%4 = r.val := rfl
    apply (h r).exactStep hr
    unfold firstCandidate
    split <;> omega
  have a := (h 1).upper 5 (by decide)
  have b := (h 2).upper 6 (by decide)
  have c := (h 3).upper 7 (by decide)
  have d := (h 0).upper 8 (by decide)
  change offset 5 ≤ 10 at a
  change offset 6 ≤ 10 at b
  change offset 7 ≤ 12 at c
  change offset 8 ≤ 8 at d
  have hi : total 5 ≤ 5^2 + 9 := by
    have eq := window_identity 5
    change 4*(total 5 + 1) = 4*5^2 + offset 5 + offset 6 + offset 7 + offset 8 at eq
    omega
  have lo := window_lower 5 le_rfl
  have cap := cofinal_of_permanent e
  rwa [show total 5 - 5^2 = 9 by omega] at cap

/-- A single aggregate upper bound at arbitrarily late windows determines all eight data. -/
theorem proposed_iff : Proposed ↔ CofinalCap 9 :=
  ⟨Proposed.cofinal, CofinalCap.proposed⟩

theorem proposed_cutoff (h : Proposed) (M : ℕ) :
    (∀ n, M ≤ n → ExactStep n) ↔ 5 ≤ M := by
  rw [permanent_iff h]
  have eq : cutoff firstCandidate = 5 := by decide
  rw [eq]

#print axioms bounded_iff_permanent
#print axioms window_lower
#print axioms proposed_iff
#print axioms proposed_cutoff

end Paper7Threshold
