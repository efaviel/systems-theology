module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelThreeExact

/-!
# Exact and linear recovery

Let S be the normalized, physically feasible differences before any
calibration equations are imposed. Unit directions in S and their
limits give different recovery tests. No convexity is needed for the
equivalence below. For matrix effects, kernel compression identifies
the limits, using a full-rank inward perturbation.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Recovery
noncomputable section
open Set Metric

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [NormedAddCommGroup F] [NormedSpace ℝ F]

def directions (S : Set E) : Set E :=
  {x | ∃ z ∈ S, z ≠ 0 ∧ x = ‖z‖⁻¹ • z}

variable (S : Set E) (A : E →L[ℝ] F)

theorem unit_limit : closure (directions S) ⊆ sphere (0:E) 1 := by
  apply closure_minimal _ isClosed_sphere
  rintro x ⟨z,_,p,rfl⟩
  rw [mem_sphere,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity),
    inv_mul_cancel₀ (norm_ne_zero_iff.mpr p)]

theorem unique_iff : (∀ z ∈ S, A z = 0 → z = 0) ↔
    ∀ x ∈ directions S, A x ≠ 0 := by
  constructor
  · rintro h _ ⟨z,w,p,rfl⟩ eq
    rw [map_smul,smul_eq_zero] at eq
    exact p (h z w (eq.resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr p))))
  · intro h z w p
    by_contra q
    apply h (‖z‖⁻¹ • z) ⟨z,w,q,rfl⟩
    simp [p]

theorem margin_iff (m : ℝ) :
    (∀ z ∈ S, m * ‖z‖ ≤ ‖A z‖) ↔
    ∀ x ∈ closure (directions S), m ≤ ‖A x‖ := by
  have h (z : E) (hz : z ≠ 0) : m ≤ ‖A (‖z‖⁻¹ • z)‖ ↔ m * ‖z‖ ≤ ‖A z‖ := by
    rw [map_smul,norm_smul,Real.norm_of_nonneg (by positivity),
      le_inv_mul_iff₀ (norm_pos_iff.mpr hz),mul_comm]
  constructor
  · intro bounds
    have l : directions S ⊆ {x | m ≤ ‖A x‖} := by
      rintro x ⟨z,w,p,rfl⟩
      exact (h z p).mpr (bounds z w)
    exact fun _ hx => closure_minimal l (isClosed_le continuous_const A.continuous.norm) hx
  · intro margin z w
    by_cases e : z = 0
    · simp [e]
    exact (h z e).mp (margin _ (subset_closure ⟨z,w,e,rfl⟩))

theorem compact [ProperSpace E] : IsCompact (closure (directions S)) :=
  (isCompact_sphere (0:E) 1).of_isClosed_subset isClosed_closure (unit_limit S)

/-- Even if the minimizing direction cannot be realized by an actual
competing measurement, its limiting gain is the exact global margin. -/
theorem best [ProperSpace E] (nonempty : (directions S).Nonempty) :
    ∃ x ∈ closure (directions S), ∀ m : ℝ, (∀ z ∈ S, m*‖z‖ ≤ ‖A z‖) ↔ m ≤ ‖A x‖ := by
  obtain ⟨x,hx,minimum⟩ := (compact S).exists_isMinOn
    (nonempty.mono subset_closure) A.continuous.norm.continuousOn
  refine ⟨x,hx,fun m => ?_⟩
  rw [margin_iff S A m]
  exact ⟨fun h => h x hx,fun h _ hy => h.trans (minimum hy)⟩

theorem stable_iff [ProperSpace E] :
    (∃ m : ℝ, 0 < m ∧ ∀ z ∈ S, m * ‖z‖ ≤ ‖A z‖) ↔
    ∀ x ∈ closure (directions S), A x ≠ 0 := by
  constructor
  · rintro ⟨m,h,b⟩ x hx
    exact norm_pos_iff.mp (h.trans_le ((margin_iff S A m).mp b x hx))
  · intro u
    by_cases t : (directions S).Nonempty
    · obtain ⟨x,hx,p⟩ := best S A t
      exact ⟨_,norm_pos_iff.mpr (u x hx),(p _).mpr le_rfl⟩
    · exact ⟨1,one_pos,(margin_iff S A _).mpr (by simp [Set.not_nonempty_iff_eq_empty.mp t])⟩


/-- The block estimate needed to take a positive step. Here l is a
support eigenvalue bound, b measures the kernel component, and the
cross term vanishes on the nullspace of the compression. -/
theorem inward (l s M ε a b : ℝ) (he : 0 < ε) (hs : 0 ≤ s)
    (small : s * (M * ε + M ^ 2) ≤ l * ε) :
    0 ≤ (l - s*M)*a^2 - 2*s*M*a*b + s*ε*b^2 := by
  apply nonneg_of_mul_nonneg_left _ he
  nlinarith only [mul_le_mul_of_nonneg_right small (sq_nonneg a),
    mul_nonneg hs (sq_nonneg (M*a-ε*b))]

/-- Combine signed coordinate bounds for the worst four-dimensional
effect. A squared bound on the sum of costs avoids rounding individual
square roots. The common residual is charged once in Euclidean norm. -/
theorem combine (x a : Fin 16 → ℝ) (u e T K δ : ℝ)
    (ht : 0 ≤ T) (he : 0 ≤ e) (hd : 0 ≤ δ) (hk : 0 ≤ K)
    (small : 4*e < 1)
    (block : T^2 ≤ ∑ i, x i ^ 2)
    (coord : ∀ i, |x i| ≤ a i * u + e * T)
    (cost : (∑ i, a i ^ 2) * u^2 ≤ (K * δ * (1-4*e))^2) :
    T ≤ K * δ := by
  let v := K * δ * (1-4*e)
  have hv : 0 ≤ v := mul_nonneg (by positivity) (by linarith)
  have cross : (∑ i, a i * u) ≤ 4 * v := by
    have z := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ a (fun _ => u)
    simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
      Nat.cast_ofNat] at z
    apply (le_abs_self _).trans
    apply (sq_le_sq₀ (abs_nonneg _) (by positivity)).mp
    rw [sq_abs]
    change _ ≤ v ^ 2 at cost
    nlinarith only [z,cost]
  have h : T^2 ≤ (v + 4 * e * T)^2 := by
    refine block.trans ((Finset.sum_le_sum (fun i _ =>
      sq_le_sq' (abs_le.mp (coord i)).1 (abs_le.mp (coord i)).2)).trans ?_)
    simp only [add_sq, mul_pow, Finset.sum_add_distrib, ← Finset.sum_mul,
      ← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul, Nat.cast_ofNat]
    change _ ≤ v ^ 2 at cost
    rw [← Finset.sum_mul] at cross
    nlinarith only [cost,mul_le_mul_of_nonneg_right cross (mul_nonneg he ht)]
  have z := (sq_le_sq₀ ht (by positivity)).mp h
  apply le_of_mul_le_mul_right _ (sub_pos.mpr small)
  unfold v at z
  linarith only [z]

open Cover in
/-- Every three-pair choice either misses a label bit or has one of
the two kinds of checked perturbation certificates. -/
theorem all_triples (i j k : Fin 6) (a : i < j) (b : j < k) :
    triangle (masks i) (masks j) (masks k) = true ∨
    (∃ o, checked o = true ∧ agrees (masks i) (masks j) (masks k) o = true) ∨
    (∃ z n, Special.valid z = true ∧ Special.extra z n = true ∧
      ((masks i = n ∧ masks j = 5 ∧ masks k = 9) ∨
       (masks i = 5 ∧ masks j = n ∧ masks k = 9) ∨
       (masks i = 5 ∧ masks j = 9 ∧ masks k = n))) := by
  cases h : triangle (masks i) (masks j) (masks k) with
  | true => exact Or.inl rfl
  | false =>
    right
    cases g : analytic (masks i) (masks j) (masks k) with
    | false => exact Or.inl (three i j k a b h g)
    | true =>
      right
      simp only [analytic, Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at g
      rcases g with ((⟨⟨p,q⟩,r⟩ | ⟨⟨p,q⟩,r⟩) | ⟨⟨p,q⟩,r⟩)
      · obtain ⟨v,w⟩ := (by simpa only [Bool.and_eq_true] using Special.star_ok : Special.valid Special.star = true ∧ Special.extra Special.star 3 = true)
        exact ⟨_,_,v,w,Or.inl ⟨p,q,r⟩⟩
      · obtain ⟨v,w⟩ := (by simpa only [Bool.and_eq_true] using Special.path_ok : Special.valid Special.path = true ∧ Special.extra Special.path 6 = true)
        exact ⟨_,_,v,w,Or.inr (Or.inl ⟨p,q,r⟩)⟩
      · obtain ⟨v,w⟩ := (by simpa only [Bool.and_eq_true] using Special.other_ok : Special.valid Special.other = true ∧ Special.extra Special.other 10 = true)
        exact ⟨_,_,v,w,Or.inr (Or.inr ⟨p,q,r⟩)⟩

end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows.Recovery
end
