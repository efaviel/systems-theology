import Core.RootedBasis
import Core.RootedCells
import DeckFork.Observations
import DeckLocal.RigidCoreRank

/-! Four rooted moments transport a rationally defined cell indicator through a nine-deck. -/

namespace ThreeProblems.Core.RootedFourth

open scoped BigOperators
open RootedBasis

variable {I V W : Type*} [Fintype I] [Fintype V] [Fintype W]

/-- Linear observations and their same-root quadratic products. -/
def quadratic (A : I → V → ℤ) : I ⊕ (I × I) → V → ℤ
  | .inl i, x => A i x
  | .inr (i, j), x => A i x * A j x

private def defectCoefficients (m : ℤ) (c : I → ℤ) : I ⊕ (I × I) → ℤ
  | .inl i => -m * c i
  | .inr (i, j) => c i * c j

omit [Fintype V] in
private theorem mix_quadratic (A : I → V → ℤ) (m : ℤ) (c : I → ℤ) (x : V) :
    mix (quadratic A) (defectCoefficients m c) x = mix A c x * (mix A c x - m) := by
  classical
  unfold mix
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
  change (∑ i, (-m * c i) * A i x) + (∑ i, ∑ j, (c i * c j) * (A i x * A j x)) = _
  have linear : (∑ i, (-m * c i) * A i x) = -m * ∑ i, c i * A i x := by
    simp only [Finset.mul_sum, mul_assoc]
  have product : (∑ i, ∑ j, (c i * c j) * (A i x * A j x)) =
      (∑ i, c i * A i x) * ∑ j, c j * A j x := by
    simp only [Finset.sum_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro i _
    apply Finset.sum_congr rfl
    intro j _
    ring
  rw [linear, product]
  ring

/-- Equal second through fourth moments transport the two roots of a quadratic
polynomial, even when their difference is a nonunit. -/
theorem zero_or_scale_of_gram (A : I → V → ℤ) (B : I → W → ℤ)
    (gram : ∀ i j, dot (quadratic A i) (quadratic A j) =
      dot (quadratic B i) (quadratic B j))
    (m : ℤ) (c : I → ℤ) (known : ∀ x, mix A c x = 0 ∨ mix A c x = m) :
    ∀ y, mix B c y = 0 ∨ mix B c y = m := by
  classical
  let d := defectCoefficients m c
  have zero (x : V) : mix (quadratic A) d x = 0 := by
    change mix (quadratic A) (defectCoefficients m c) x = 0
    rw [mix_quadratic]
    rcases known x with h | h <;> simp [h]
  have transported : dot (mix (quadratic A) d) (mix (quadratic A) d) =
      dot (mix (quadratic B) d) (mix (quadratic B) d) := by
    simp only [dot_mix, gram]
  have sum_zero : ∑ y, mix (quadratic B) d y * mix (quadratic B) d y = 0 := by
    change dot (mix (quadratic B) d) (mix (quadratic B) d) = 0
    rw [← transported]
    simp [dot, zero]
  intro y
  have sq := (Finset.sum_eq_zero_iff_of_nonneg
    (fun y _ => mul_self_nonneg (mix (quadratic B) d y))).mp sum_zero y (Finset.mem_univ _)
  have root : mix (quadratic B) (defectCoefficients m c) y = 0 :=
    (mul_eq_zero.mp sq).elim id id
  rw [mix_quadratic] at root
  exact (mul_eq_zero.mp root).imp_right sub_eq_zero.mp

private theorem total_scale (m : ℤ) (f : V → ℤ) :
    total (fun x => m * f x) = m * total f := by simp only [total, Finset.mul_sum]

private theorem dot_scale (m k : ℤ) (f g : V → ℤ) :
    dot (fun x => m * f x) (fun x => k * g x) = (m * k) * dot f g := by
  simp only [dot, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  ring

private theorem edge_scale (r : V → V → Prop) [DecidableRel r] (m k : ℤ) (f g : V → ℤ) :
    edge r (fun x => m * f x) (fun x => k * g x) = (m * k) * edge r f g := by
  simp only [edge, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro x _
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r x y
  · simp [h]
    ring
  · simp [h]

/-- A finite family of rational coefficients admits one common nonzero integer scale. -/
theorem clear_denominators (q : I → ℚ) :
    ∃ m : ℤ, m ≠ 0 ∧ ∃ c : I → ℤ, ∀ i, (c i : ℚ) = (m : ℚ) * q i := by
  classical
  let d (i : I) : ℤ := (q i).den
  let m : ℤ := ∏ i, d i
  let c (i : I) : ℤ := (q i).num * ∏ j ∈ Finset.univ.erase i, d j
  have nz (i : I) : d i ≠ 0 := by
    change ((q i).den : ℤ) ≠ 0
    exact_mod_cast (q i).den_nz
  refine ⟨m, Finset.prod_ne_zero_iff.mpr (fun i _ => nz i), c, fun i => ?_⟩
  have split : (∏ j ∈ Finset.univ.erase i, d j) * d i = m :=
    Finset.prod_erase_mul Finset.univ d (Finset.mem_univ i)
  have den_nz : ((q i).den : ℚ) ≠ 0 := by exact_mod_cast (q i).den_nz
  have num : ((q i).num : ℚ) = q i * (d i : ℚ) := by
    simpa only [d, Int.cast_natCast] using (div_eq_iff den_nz).mp (q i).num_div_den
  change (((q i).num * ∏ j ∈ Finset.univ.erase i, d j : ℤ) : ℚ) = (m : ℚ) * q i
  rw [← split, Int.cast_mul, Int.cast_mul, num]
  ring

private theorem weighted_power_eq {R : Type*} [CommSemiring R]
    (A : I → V → R) (B : I → W → R) (q : I → R) (e : ℕ)
    (observed : ∀ p : Fin e → I, (∑ x, ∏ j, A (p j) x) = ∑ y, ∏ j, B (p j) y) :
    (∑ x, (∑ i, q i * A i x) ^ e) = ∑ y, (∑ i, q i * B i y) ^ e := by
  classical
  simp only [Fintype.sum_pow, Finset.prod_mul_distrib]
  calc
    _ = ∑ p : Fin e → I, ∑ x, (∏ j, q (p j)) * ∏ j, A (p j) x := Finset.sum_comm
    _ = ∑ p : Fin e → I, ∑ y, (∏ j, q (p j)) * ∏ j, B (p j) y := by
      simp only [← Finset.mul_sum, observed]
    _ = _ := Finset.sum_comm

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DeckFork (RootProbe atRoot)

variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private def quadraticArity (d : I → ℕ) : I ⊕ (I × I) → ℕ
  | .inl i => d i
  | .inr (i, j) => d i + d j

private noncomputable def quadraticProbe {d : I → ℕ} (P : ∀ i, RootProbe (d i)) :
    ∀ u : I ⊕ (I × I), RootProbe (quadraticArity d u)
  | .inl i => P i
  | .inr (i, j) => DeckFork.mulProbe (P i) (P j)

omit [Fintype I] in
private theorem root_quadratic (r : Fin n → Fin n → Prop) [DecidableRel r]
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (u : I ⊕ (I × I)) (x : Fin n) :
    atRoot r (quadraticProbe P u) x = quadratic (fun i => atRoot r (P i)) u x := by
  rcases u with i | ⟨i, j⟩
  · rfl
  · exact DeckFork.atRoot_mulProbe r (P i) (P j) x

/-- Every power through four of a rational linear combination of rooted
observations on at most three points is determined by the nine-deck. -/
theorem rational_moment_eq (deck : SameDeck r s 9) (hn : 9 ≤ n)
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (small : ∀ i, d i ≤ 2)
    (q : I → ℚ) (e : ℕ) (he : e ≤ 4) :
    (∑ x, (∑ i, q i * (atRoot r (P i) x : ℚ)) ^ e) =
      ∑ y, (∑ i, q i * (atRoot s (P i) y : ℚ)) ^ e := by
  apply weighted_power_eq _ _ q e
  intro u
  have integral : (∑ x, ∏ j, atRoot r (P (u j)) x) = ∑ y, ∏ j, atRoot s (P (u j)) y := by
    interval_cases e
    · simp
    · simpa [Fin.prod_univ_succ] using DeckFork.rootTotal_eq deck hn (P (u 0)) (by
        have := small (u 0); omega)
    · simpa [Fin.prod_univ_succ] using DeckFork.sameRootPair_eq deck hn (P (u 0)) (P (u 1)) (by
        have := small (u 0); have := small (u 1); omega)
    · simpa [Fin.prod_univ_succ, mul_assoc] using
        DeckFork.sameRootTriple_eq deck hn (P (u 0)) (P (u 1)) (P (u 2)) (by
          have := small (u 0); have := small (u 1); have := small (u 2); omega)
    · simpa [Fin.prod_univ_succ, mul_assoc] using
        DeckFork.sameRootFour_eq deck hn (P (u 0)) (P (u 1)) (P (u 2)) (P (u 3)) (by
          have := small (u 0); have := small (u 1); have := small (u 2); have := small (u 3); omega)
  exact_mod_cast integral

/-- A nonzero integer multiple of a cell indicator stays two-valued on every
nine-deck mate. This step allows arbitrary common denominators. -/
theorem zero_or_scale_of_sameDeck (deck : SameDeck r s 9) (hn : 9 ≤ n)
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (small : ∀ i, d i ≤ 2)
    (m : ℤ) (c : I → ℤ)
    (old : ∀ x, mix (fun i => atRoot r (P i)) c x = 0 ∨ mix (fun i => atRoot r (P i)) c x = m) :
    ∀ y, mix (fun i => atRoot s (P i)) c y = 0 ∨ mix (fun i => atRoot s (P i)) c y = m := by
  apply zero_or_scale_of_gram _ _ _ m c old
  have bound (u : I ⊕ (I × I)) : quadraticArity d u ≤ 4 := by
    rcases u with i | ⟨i, j⟩
    · exact (small i).trans (by decide)
    · exact Nat.add_le_add (small i) (small j)
  intro u v
  simpa only [dot, root_quadratic] using
    DeckFork.sameRootPair_eq deck hn (quadraticProbe P u) (quadraticProbe P v) (by
      have := bound u; have := bound v; omega)

omit [Fintype V] in
private theorem cleared_mix (A : I → V → ℤ) {c : I → ℤ} {q : I → ℚ} {m : ℤ}
    (h : ∀ i, (c i : ℚ) = (m : ℚ) * q i) (x : V) :
    (mix A c x : ℚ) = (m : ℚ) * ∑ i, q i * (A i x : ℚ) := by
  simp only [mix, Int.cast_sum, Int.cast_mul, h, mul_assoc, Finset.mul_sum]

/-- The original rational coefficients themselves give a binary target
selector whenever they give a binary source selector. -/
theorem zero_or_one_of_rational_selector (deck : SameDeck r s 9) (hn : 9 ≤ n)
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (small : ∀ i, d i ≤ 2) (q : I → ℚ)
    (old : ∀ x, (∑ i, q i * (atRoot r (P i) x : ℚ)) = 0 ∨
                (∑ i, q i * (atRoot r (P i) x : ℚ)) = 1) :
    ∀ y, (∑ i, q i * (atRoot s (P i) y : ℚ)) = 0 ∨
          (∑ i, q i * (atRoot s (P i) y : ℚ)) = 1 := by
  obtain ⟨m, hm, c, hc⟩ := clear_denominators q
  have integral (x : Fin n) : mix (fun i => atRoot r (P i)) c x = 0 ∨
      mix (fun i => atRoot r (P i)) c x = m := by
    have h := cleared_mix (fun i => atRoot r (P i)) hc x
    rcases old x with hx | hx
    · left
      rw [hx, mul_zero] at h
      exact_mod_cast h
    · right
      rw [hx, mul_one] at h
      exact_mod_cast h
  intro y
  have val := cleared_mix (fun i => atRoot s (P i)) hc y
  have nonzero : (m : ℚ) ≠ 0 := by exact_mod_cast hm
  rcases zero_or_scale_of_sameDeck deck hn P small m c integral y with h | h
  · left
    rw [h, Int.cast_zero] at val
    exact (mul_eq_zero.mp val.symm).resolve_left nonzero
  · right
    rw [h] at val
    apply mul_left_cancel₀ nonzero
    simpa only [mul_one] using val.symm


variable {J : Type*}

/-- Different cells may require different denominators. The comparison relation
may have arbitrary cells and is reconstructed from its nine-deck. -/
theorem recover_of_scaled_cells (deck : SameDeck r s 9) (hn : 9 ≤ n)
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (small : ∀ i, d i ≤ 2) (p : Fin n → J)
    (selectors : ∀ j, ∃ m : ℤ, m ≠ 0 ∧ ∃ c : I → ℤ,
      mix (fun i => atRoot r (P i)) c = fun x => m * RootedCells.indicator p j x)
    (uniform : ∀ x y x' y', p x = p x' → p y = p y' → (r x y ↔ r x' y')) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  choose m hm c hc using selectors
  let A := fun i => atRoot r (P i)
  let B := fun i => atRoot s (P i)
  let g (j : J) (y : Fin n) : ℤ := if mix B (c j) y = m j then 1 else 0
  have old (j : J) : mix A (c j) = fun x => m j * RootedCells.indicator p j x := hc j
  have bits (j : J) : ∀ y, mix B (c j) y = 0 ∨ mix B (c j) y = m j := by
    apply zero_or_scale_of_sameDeck deck hn P small
    intro x
    change mix A (c j) x = 0 ∨ mix A (c j) x = m j
    rw [old]
    by_cases hx : p x = j <;> simp [RootedCells.indicator, hx]
  have newCell (j : J) : mix B (c j) = fun y => m j * g j y := by
    funext y
    rcases bits j y with h | h
    · simp [g, h, Ne.symm (hm j)]
    · simp [g, h]
  have ht (i : I) : total (A i) = total (B i) :=
    DeckFork.rootTotal_eq deck hn (P i) (by have := small i; omega)
  have hd (i j : I) : dot (A i) (A j) = dot (B i) (B j) :=
    DeckFork.sameRootPair_eq deck hn (P i) (P j) (by have := small i; have := small j; omega)
  have he (i j : I) : edge r (A i) (A j) = edge s (B i) (B j) :=
    DeckFork.edgePair_eq deck hn (P i) (P j) (by have := small i; have := small j; omega)
  apply RootedCells.recover r s p g _ _ _ uniform
  · intro j
    have h : total (mix A (c j)) = total (mix B (c j)) := by simp only [total_mix, ht]
    rw [old, newCell, total_scale, total_scale] at h
    exact mul_left_cancel₀ (hm j) h
  · intro j k
    have h : dot (mix A (c j)) (mix A (c k)) = dot (mix B (c j)) (mix B (c k)) := by
      simp only [dot_mix, hd]
    simp only [old, newCell, dot_scale] at h
    exact mul_left_cancel₀ (mul_ne_zero (hm j) (hm k)) h
  · intro j k
    have h : edge r (mix A (c j)) (mix A (c k)) = edge s (mix B (c j)) (mix B (c k)) := by
      simp only [edge_mix, he]
    simp only [old, newCell, edge_scale] at h
    exact mul_left_cancel₀ (mul_ne_zero (hm j) (hm k)) h

/-- Any source partition whose cells have rational three-point selectors and
whose ordered cell pairs have constant adjacency is reconstructible. -/
theorem recover_of_rational_cells (deck : SameDeck r s 9) (hn : 9 ≤ n)
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (small : ∀ i, d i ≤ 2) (p : Fin n → J)
    (selectors : ∀ j, ∃ q : I → ℚ, ∀ x,
      (∑ i, q i * (atRoot r (P i) x : ℚ)) = (RootedCells.indicator p j x : ℚ))
    (uniform : ∀ x y x' y', p x = p x' → p y = p y' → (r x y ↔ r x' y')) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  apply recover_of_scaled_cells deck hn P small p _ uniform
  intro j
  obtain ⟨q, hq⟩ := selectors j
  obtain ⟨m, hm, c, hc⟩ := clear_denominators q
  refine ⟨m, hm, c, funext fun x => ?_⟩
  have z : (mix (fun i => atRoot r (P i)) c x : ℚ) = (m : ℚ) * (RootedCells.indicator p j x : ℚ) := by
    rw [cleared_mix _ hc, hq]
  exact_mod_cast z

/-- Rational selectors for the actual joint incoming and outgoing twin classes
alone suffice, with unrestricted twin multiplicities. -/
theorem recover_of_rational_twin_cells (deck : SameDeck r s 9) (hn : 9 ≤ n)
    {d : I → ℕ} (P : ∀ i, RootProbe (d i)) (small : ∀ i, d i ≤ 2)
    (selectors : ∀ j : DeckLocal.RigidCore.Classes r, ∃ q : I → ℚ, ∀ x,
      (∑ i, q i * (atRoot r (P i) x : ℚ)) =
        (RootedCells.indicator (DeckLocal.RigidCore.classOf r) j x : ℚ)) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  apply recover_of_rational_cells deck hn P small (DeckLocal.RigidCore.classOf r) selectors
  intro x y x' y' hx hy
  rw [← DeckLocal.RigidCore.quotient_pull r x y, ← DeckLocal.RigidCore.quotient_pull r x' y', hx, hy]

/-- Each realized twin class can use its own finite list of rooted probes. -/
theorem recover_of_twin_selectors (deck : SameDeck r s 9) (hn : 9 ≤ n)
    (span : ∀ j : DeckLocal.RigidCore.Classes r, ∃ a : ℕ, ∃ d : Fin a → ℕ,
      (∀ i, d i ≤ 2) ∧ ∃ P : ∀ i, RootProbe (d i), ∃ q : Fin a → ℚ, ∀ x,
        (∑ i, q i * (atRoot r (P i) x : ℚ)) =
          (RootedCells.indicator (DeckLocal.RigidCore.classOf r) j x : ℚ)) :
    ∃ e : Fin n ≃ Fin n, ∀ x y, r x y ↔ s (e x) (e y) := by
  classical
  choose a d small P q evaluate using span
  let D (u : Σ j, Fin (a j)) := d u.1 u.2
  let F (u : Σ j, Fin (a j)) : RootProbe (D u) := P u.1 u.2
  apply recover_of_rational_twin_cells deck hn F (fun u => small u.1 u.2)
  intro j
  refine ⟨fun u => if u.1 = j then q u.1 u.2 else 0, fun x => ?_⟩
  rw [Fintype.sum_sigma]
  have select (u : DeckLocal.RigidCore.Classes r) :
      (∑ i, (if u = j then q u i else 0) * (atRoot r (P u i) x : ℚ)) =
        if u = j then ∑ i, q u i * (atRoot r (P u i) x : ℚ) else 0 := by
    by_cases h : u = j <;> simp [h]
  simpa only [F, select, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using evaluate j x

#print axioms rational_moment_eq
#print axioms zero_or_one_of_rational_selector
#print axioms recover_of_rational_twin_cells
#print axioms recover_of_twin_selectors

end ThreeProblems.Core.RootedFourth
