import KProof.CandidateSets

/-!
# Quadratic path length for the certified candidate moves

For N mutable bits, there are N(N+1)/2 possible pairs of initial and
later one counts with sum less than N, together with the complete word.
Strict growth of graph Kemeny gives distinct pairs throughout the path.
This applies to every choice among strictly improving candidates.
-/

namespace ThreeProblems.KProof.CertifiedPath

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination

private def triangle : ℕ → ℕ
  | 0 => 0
  | n+1 => triangle n+n+1

private theorem triangle_strict : StrictMono triangle := strictMono_nat_of_lt_succ (by
  intro n
  change triangle n < triangle n + n + 1
  omega)

private theorem twice_triangle (n : ℕ) : 2*triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle, Nat.mul_add, Nat.mul_add, ih]
    ring

private def index (N a k : ℕ) := if a = N then triangle N else triangle (a+k)+a

private theorem ordinary_lt {N a k : ℕ} (h : a+k < N) : triangle (a+k)+a < triangle N := by
  have hh := triangle_strict.monotone (Nat.succ_le_of_lt h)
  change triangle (a+k)+(a+k)+1 ≤ triangle N at hh
  omega

private theorem index_le {N a k : ℕ} (h : a+k < N ∨ a=N ∧ k=0) :
    index N a k ≤ triangle N := by
  rcases h with h|⟨h,_⟩
  · rw [index,ite_eq_right (by omega)]
    exact (ordinary_lt h).le
  · rw [index,ite_eq_left h]

private theorem index_eq {N a k b v : ℕ} (ha : a+k < N ∨ a=N ∧ k=0)
    (hb : b+v < N ∨ b=N ∧ v=0) (he : index N a k = index N b v) :
    (a,k)=(b,v) := by
  rcases ha with h|⟨h,rfl⟩
  · have hn : a ≠ N := by omega
    rw [index,ite_eq_right hn] at he
    rcases hb with h'|⟨h',rfl⟩
    · rw [index,ite_eq_right (by omega)] at he
      rcases lt_trichotomy (a+k) (b+v) with hl|hl|hl
      · have hk := ordinary_lt (N := b+v) hl
        omega
      · rw [hl] at he
        have : a=b := by omega
        have : k=v := by omega
        simp_all
      · have hk := ordinary_lt (N := a+k) hl
        omega
    · rw [index,ite_eq_left h'] at he
      have := ordinary_lt h
      omega
  · rw [index,ite_eq_left h] at he
    rcases hb with h'|⟨h',rfl⟩
    · rw [index,ite_eq_right (by omega)] at he
      have := ordinary_lt h'
      omega
    · simp [h,h']

theorem certified_length (N steps : ℕ) (s : Fin (steps+1) → Finset ℕ)
    (valid : ∀ i, s i ⊆ Finset.range N)
    (moves : ∀ i : Fin steps, Candidate N (s i.castSucc) (s i.succ))
    (inc : ∀ i : Fin steps, graphK (thresholdGraph (word N (s i.castSucc))) <
        graphK (thresholdGraph (word N (s i.succ)))) :
    steps ≤ N*(N+1)/2 := by
  let f (i : Fin (steps+1)) : Fin (triangle N + 1) :=
    ⟨index N (firstGap N (s i)) (later N (s i)).card, Nat.lt_succ_of_le (index_le (class_size (valid i)))⟩
  have hinj : Function.Injective f := by
    intro i j hij
    apply path_classes_inj s valid moves inc
    exact index_eq (class_size (valid i)) (class_size (valid j)) (congrArg Fin.val hij)
  have hc := Fintype.card_le_of_injective f hinj
  simp only [Fintype.card_fin] at hc
  have hv := twice_triangle N
  omega

#print axioms certified_length

end ThreeProblems.KProof.CertifiedPath
