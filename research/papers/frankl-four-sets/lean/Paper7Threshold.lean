import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCAsym.Quadratic

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
Paper 7, a bounded second-order error and its first permanent indices.
The imported recurrence is applied to the original threshold.
-/

namespace Paper7Threshold

/-- The scaled offset. The original lower bound makes subtraction exact. -/
noncomputable def offset (n : ℕ) : ℕ := 4 * fcFour n + 3 * n - n ^ 2

noncomputable def excess (n : ℕ) : ℤ :=
  4 * (fcFour n : ℤ) - (n : ℤ) * ((n : ℤ) - 3)

def Uniform (C : ℕ) : Prop :=
  ∀ n : ℕ, 4 * fcFour n + 3 * n ≤ n ^ 2 + C

def ExactStep (n : ℕ) : Prop :=
  fcFour (n + 4) = fcFour n + 2 * n + 1

theorem offset_eq (n : ℕ) :
    4 * fcFour n + 3 * n = n ^ 2 + offset n := by
  have := FCAsym.fcFour_lower n
  unfold offset
  omega

theorem signed_offset (n : ℕ) : excess n = (offset n : ℤ) := by
  have e := congrArg (fun x : ℕ => (x : ℤ)) (offset_eq n)
  push_cast at e
  unfold excess
  linarith

theorem uniform_iff (C : ℕ) : Uniform C ↔ ∀ n, offset n ≤ C := by
  unfold Uniform
  constructor
  · intro h n
    have h1 := h n
    have h2 := offset_eq n
    omega
  · intro h n
    rw [offset_eq]
    exact Nat.add_le_add_left (h n) _

theorem step_gain (n : ℕ) :
    offset (n + 4) = offset n + 4 * (fcFour (n + 4) - (fcFour n + 2 * n + 1)) := by
  have sq : (n + 4)^2 = n^2 + 8*n + 16 := by ring
  have n0 := offset_eq n
  have n1 := offset_eq (n + 4)
  have h := frankl_fc_four_threshold_recurrence n
  omega

theorem exactStep_iff (n : ℕ) : ExactStep n ↔ offset (n + 4) = offset n := by
  have h := frankl_fc_four_threshold_recurrence n
  have e := step_gain n
  unfold ExactStep
  omega

theorem gain (n m : ℕ) (hr : n % 4 = m % 4) (hle : n ≤ m) :
    ∃ k : ℕ, offset m = offset n + 4*k := by
  obtain ⟨d,rfl⟩ : ∃ d : ℕ, m = n + 4*d := ⟨m/4 - n/4, by omega⟩
  clear hr hle
  induction d with
  | zero => exact ⟨0, by simp⟩
  | succ d ih =>
    obtain ⟨k,hk⟩ := ih
    have hs : n + 4*(d+1) = n + 4*d + 4 := by omega
    refine ⟨k + (fcFour (n+4*d+4) - (fcFour (n+4*d) + 2*(n+4*d) + 1)), ?_⟩
    rw [hs, step_gain]
    omega

theorem offset_mono {n m : ℕ} (hr : n % 4 = m % 4) (hle : n ≤ m) :
    offset n ≤ offset m := by
  obtain ⟨k,hk⟩ := gain n m hr hle
  omega

/-- One unit above the size of an obstruction is required. -/
theorem uniform_iff_extensions (C : ℕ) :
    Uniform C ↔ ∀ (n : ℕ) (G : Family (Fin n)), FourUniform G →
      HasDeficientExtension G → 4 * (G.card + 1) + 3 * n ≤ n ^ 2 + C := by
  constructor
  · intro h n G hu extn
    have bound := h n
    have small : ¬ fcFour n ≤ G.card :=
      fun large => (fc_four_forcing_threshold n (fcFour n)).mp le_rfl G hu large extn
    omega
  · intro h n
    obtain ⟨m,hm⟩ : ∃ m, fcFour n = m + 1 := by unfold fcFour; exact ⟨_, rfl⟩
    by_contra bad
    have lim : fcFour n ≤ m := by
      apply (fc_four_forcing_threshold n m).mpr
      intro G hu large extn
      have := h n G hu extn
      omega
    omega

/-- s is the first actual index of residue r with maximal offset z. -/
structure Sharp (r : Fin 4) (z s : ℕ) : Prop where
  residue : s % 4 = r.val
  upper : ∀ n, n % 4 = r.val → offset n ≤ z
  hit : ∀ n, n % 4 = r.val → (offset n = z ↔ s ≤ n)

theorem sharp_exists {C : ℕ} (h : Uniform C) (r : Fin 4) :
    ∃ z s : ℕ, Sharp r z s := by
  classical
  let attained (z : ℕ) := ∃ n : ℕ, n % 4 = r.val ∧ offset n = z
  let z := Nat.findGreatest attained C
  have bound := (uniform_iff C).mp h
  have hz : attained z := Nat.findGreatest_spec (bound r.val)
    (show attained (offset r.val) from ⟨r.val, Nat.mod_eq_of_lt r.isLt, rfl⟩)
  have upper (n : ℕ) (hn : n % 4 = r.val) : offset n ≤ z :=
    Nat.le_findGreatest (bound n) (show attained (offset n) from ⟨n,hn,rfl⟩)
  change ∃ n : ℕ, n % 4 = r.val ∧ offset n = z at hz
  let s := Nat.find hz
  have hs : s % 4 = r.val ∧ offset s = z := Nat.find_spec hz
  refine ⟨z, s, hs.1, upper, ?_⟩
  intro n hn
  constructor
  · intro eq
    exact Nat.find_min' hz ⟨hn,eq⟩
  · intro after
    have up : offset s ≤ offset n := offset_mono (hs.1.trans hn.symm) after
    exact le_antisymm (upper n hn) (hs.2 ▸ up)

theorem Sharp.unique {r : Fin 4} {z s w t : ℕ}
    (a : Sharp r z s) (b : Sharp r w t) : z = w ∧ s = t := by
  have az := (a.hit s a.residue).mpr le_rfl
  have bz := (b.hit t b.residue).mpr le_rfl
  have zw := b.upper s a.residue
  have wz := a.upper t b.residue
  have eq : z = w := by omega
  exact ⟨eq, le_antisymm ((a.hit t b.residue).mp (bz.trans eq.symm))
    ((b.hit s a.residue).mp (az.trans eq))⟩

theorem Sharp.exactStep {r : Fin 4} {z s : ℕ} (a : Sharp r z s)
    {n : ℕ} (hr : n % 4 = r.val) (hs : s ≤ n) : ExactStep n := by
  apply (exactStep_iff n).mpr
  exact ((a.hit (n+4) (by omega)).mpr (by omega)).trans ((a.hit n hr).mpr hs).symm

theorem Sharp.last_strict {r : Fin 4} {z s : ℕ} (a : Sharp r z s)
    (hs : 4 ≤ s) : fcFour (s-4) + 2*(s-4) + 1 < fcFour s := by
  have bad : ¬ ExactStep (s-4) := by
    intro step
    have eq := (exactStep_iff _).mp step
    rw [Nat.sub_add_cancel hs] at eq
    have old : offset (s-4) = z := eq.symm.trans ((a.hit s a.residue).mpr le_rfl)
    have small := (a.hit (s-4) (by have := a.residue; omega)).mp old
    omega
  unfold ExactStep at bad
  have recn := frankl_fc_four_threshold_recurrence (s-4)
  rw [Nat.sub_add_cancel hs] at bad recn
  omega

/-- The precise global starting index is three below the latest residue start. -/
def cutoff (s : Fin 4 → ℕ) : ℕ := Finset.univ.sup s - 3

theorem permanent_iff {z s : Fin 4 → ℕ} (h : ∀ r, Sharp r (z r) (s r)) (M : ℕ) :
    (∀ n : ℕ, M ≤ n → ExactStep n) ↔ cutoff s ≤ M := by
  unfold cutoff
  constructor
  · intro allSteps
    suffices Finset.univ.sup s ≤ M + 3 by omega
    apply Finset.sup_le
    intro r _
    by_contra failed
    have pos : 4 ≤ s r := by omega
    have strict := (h r).last_strict pos
    have eq := allSteps (s r-4) (by omega)
    unfold ExactStep at eq
    rw [Nat.sub_add_cancel pos] at eq
    omega
  · intro cut n after
    let r : Fin 4 := ⟨n%4, Nat.mod_lt _ (by decide)⟩
    have hr : n%4 = r.val := rfl
    have hs := (h r).residue
    have le : s r ≤ Finset.univ.sup s := Finset.le_sup (f := s) (Finset.mem_univ r)
    exact (h r).exactStep hr (by omega)

theorem stabilization {C : ℕ} (h : Uniform C) :
    ∃ z s : Fin 4 → ℕ, (∀ r, Sharp r (z r) (s r)) ∧
      ∃ N : ℕ, ∀ M : ℕ, (∀ n : ℕ, M ≤ n → ExactStep n) ↔ N ≤ M := by
  choose z s hs using sharp_exists h
  exact ⟨z,s,hs,cutoff s,permanent_iff hs⟩

#print axioms uniform_iff_extensions
#print axioms step_gain
#print axioms Sharp.unique
#print axioms Sharp.last_strict
#print axioms permanent_iff
#print axioms stabilization

end Paper7Threshold
