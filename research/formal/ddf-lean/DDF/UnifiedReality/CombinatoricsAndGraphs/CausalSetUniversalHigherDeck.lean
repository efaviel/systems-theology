/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Universal Higher-Deck Collisions for Bounded Alternating-Cycle Causal Sets

Part of the Divine Design Framework in systems theology.

For every integer `m >= 2`, this module constructs an explicit pair of bounded causal sets
`cycleSinglePoset m` and `cycleSplitPoset m` on `4 * m + 2` events (a single bounded
alternating `4 * m`-cycle versus a bounded disjoint union of two alternating `2 * m`-cycles)
and proves algebraically for all `m >= 2`:

1. Exact global observable agreement:
   - `chainHistogram` matches the coefficients of `(1 + X)^2 * (1 + 4*m*X + 4*m*X^2)` at every `j`.
   - `intervalAbundance` equals `8 * m` at `0`, `4 * m` at `2`, `1` at `4 * m`, and `0` elsewhere,
     yielding identical Benincasa-Dowker `intervalAction` for every volume parameter and coefficient
     vector.
   - `degreeProfile` matches identically (`(4*m+1, 0)`, `(0, 4*m+1)`, `2*m` copies of `(3, 1)`,
     and `2*m` copies of `(1, 3)`).
   - Every three-event induced subposet count `subposet3Count` agrees.
2. Exact directed induced `j`-deck equality `SameDeck` for every `j < 2 * m`, proved by
   canonical key counting, strong induction on `(vertex count, component count)` via the
   ordered union-decomposition identity, and bound-adjoining lift.
3. Exact separation at `j = 2 * m`:
   - `antichainHistogram Q j = antichainHistogram P j + (if j = 2 * m then 2 else 0)`, with
     exact counts `2` versus `4` at `j = 2 * m`.
   - `degreeCardCount` of `2`-regular `2 * m`-cards equals `0` versus `2`.
   - `¬ SameDeck P.before Q.before (2 * m)`, `¬ IsoOrDual P.before Q.before`, and honestly
     `¬ SameFiveInvariants P Q` (distinguishing Benincasa-Dowker plus `k`-deck collisions from
     full-antichain `SameFiveInvariants`).
4. Exact linear all-`k` upper bounds and sharp `k = 3` minimum on Benincasa-Dowker plus
   `k`-deck collision sizes: `sInf (BDDeckCollisionSizes 3) = 8` (achieved by `P8a` versus `P8b`),
   `sInf (BDDeckCollisionSizes (2 * m - 1)) <= 4 * m + 2` for every `m >= 2` (hence
   `<= 2 * k + 4` for odd `k >= 3` and `<= 2 * k + 6` for even `k >= 4`), paired with the
   inherited `8 <=` lower bound. Unlike the stronger five-invariant threshold
   `CollisionSizes k` (`N_k`), `BDDeckCollisionSizes k` does not require antichain counts above
   `k` to agree.
5. Exact `2 x 2` transfer-matrix Cayley-Hamilton determinant and trace-square identities for
   both `bipartiteTransferMatrix` and `lucasTransferMatrix` over any commutative ring `R`,
   together with both exact combinatorial bridges: the three-variable bipartite induced-subgraph
   enumerator over any commutative ring `R` (`bipartite_trace_eq_bipartiteCycleSum` and
   `cycle_bipartite_subgraph_sum_difference`, which vanishes in characteristic `2` via the
   factor `2`) and the Lucas antichain generating polynomial over `Polynomial ℤ`
   (`lucas_trace_eq_antichainPoly` and `cycle_antichain_poly_difference`).

## For Mathematical & Formal-Methods Researchers
**Standalone Pure-Mathematics Result:** This module proves an explicit,
all-orders algebraic family theorem for higher-deck causal-set collisions and
`2 x 2` transfer-matrix enumeration: for every `m >= 2`, the bounded alternating
`4 * m`-cycle `cycleSinglePoset m` and disjoint union of two alternating
`2 * m`-cycles `cycleSplitPoset m` on `4 * m + 2` events agree identically on
`chainHistogram`, `intervalAbundance` (hence every Benincasa-Dowker action),
`degreeProfile`, `subposet3Count`, and every directed induced `j`-deck for
`j < 2 * m`, while separating cleanly at `j = 2 * m` (`antichainHistogram`
differs by `2`, `2`-regular `2 * m`-cards equal `0` vs. `2`, and `¬ IsoOrDual`).
This yields `sInf (BDDeckCollisionSizes 3) = 8` and linear all-`k` upper bounds
`<= 2 * k + 4` (odd `k >= 3`) and `<= 2 * k + 6` (even `k >= 4`), paired with
exact Cayley-Hamilton trace identities over arbitrary commutative rings `R` for
`bipartiteTransferMatrix` and `lucasTransferMatrix` (noting that the bipartite
induced-subgraph difference vanishes in characteristic `2`).

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this standalone
combinatorial construction establishes a sharp, quantitative probe-budget price
on partial-window knowledge: a single connected cyclic order and a split pair
of disconnected cycles can look completely indistinguishable to every local probe
smaller than `2 * m` events and to every discrete Benincasa-Dowker curvature
action. Only an observation window spanning the full cycle scale `2 * m` detects
whether the underlying order is genuinely unified or fractured into disjoint
components.

### Scriptural Resonances
> Note: This module proves a standalone theorem in pure algebraic combinatorics
> and causal-set theory. Scriptural references below identify structural and
> theological resonances with its partial-window observation limits; Lean verifies
> mathematical consequences of explicit axioms and does not derive biblical
> exegesis from ZFC.

- **1 Corinthians 13:9-12** (*"For we know in part... then I shall know fully"*):
  Resonates directly with the `j < 2 * m` versus `j = 2 * m` phase boundary:
  partial-window probes below the global cycle scale cannot distinguish a unified
  order from a fractured pair of half-cycles.
- **1 Samuel 8:10-18 & Proverbs 15:22** (*"without counsel plans fail, but with
  many advisers they succeed"*): Resonates with `cycle_higher_deck_probe_budget_price`,
  warning that underfunded or overly narrow institutional oversight windows miss
  structural fragmentation disguised beneath identical local summaries.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck

open scoped BigOperators
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.Foundations.ModalAndOntology (no_readout_of_fiber_split)
open DDF.Foundations.BudgetedExclusionAndProtection (BudgetedEnvelope no_universal_escape)
open DDF.Reality.TypedBridgeConstitution (ConstraintTransfer)

set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

/-! ## Section 1: Exact `2 x 2` Transfer-Matrix Cayley-Hamilton and Lucas Identities -/

section TransferMatrices

variable {R : Type*} [CommRing R]

private theorem two_by_two_trace_sq_sub_mul_trace (B : Matrix (Fin 2) (Fin 2) R) :
    B.trace ^ 2 - (B * B).trace = 2 * B.det := by
  simp only [Matrix.trace_fin_two, Matrix.mul_apply, Fin.sum_univ_two, Matrix.det_fin_two]
  ring

/-- Universal Cayley-Hamilton trace-doubling identity for any `2 x 2` matrix over a
commutative ring `R` and any natural exponent `m`. -/
theorem matrix_two_trace_double (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ) :
    (A ^ m).trace ^ 2 - (A ^ (2 * m)).trace = 2 * A.det ^ m := by
  rw [two_mul, pow_add, ← Matrix.det_pow]
  exact two_by_two_trace_sq_sub_mul_trace (A ^ m)

/-- Three-variable bipartite transfer matrix tracking lower-layer weight `x_b`,
upper-layer weight `x_t`, and edge weight `y` along an alternating cycle. -/
def bipartiteTransferMatrix (x_b x_t y : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1 + x_b, x_t * (1 + x_b * y); 1 + x_b * y, x_t * (1 + x_b * y ^ 2)]

/-- Two-state Lucas transfer matrix tracking independent-set weight `x` along a cycle. -/
def lucasTransferMatrix (x : R) : Matrix (Fin 2) (Fin 2) R :=
  !![1, x; 1, 0]

/-- Exact determinant of the bipartite alternating-cycle transfer matrix. -/
theorem bipartiteTransferMatrix_det (x_b x_t y : R) :
    (bipartiteTransferMatrix x_b x_t y).det = x_b * x_t * (1 - y) ^ 2 := by
  rw [bipartiteTransferMatrix, Matrix.det_fin_two_of]
  ring

/-- Exact Cayley-Hamilton trace-square difference between two disjoint `2 * m`-cycles and
a single `4 * m`-cycle for the three-variable bipartite transfer matrix. -/
theorem bipartite_transfer_trace_identity (x_b x_t y : R) (m : ℕ) :
    ((bipartiteTransferMatrix x_b x_t y) ^ m).trace ^ 2 -
      ((bipartiteTransferMatrix x_b x_t y) ^ (2 * m)).trace =
      2 * x_b ^ m * x_t ^ m * (1 - y) ^ (2 * m) := by
  rw [matrix_two_trace_double, bipartiteTransferMatrix_det, mul_pow, mul_pow, ← pow_mul]
  ring

/-- Exact determinant of the Lucas independent-set transfer matrix. -/
theorem lucasTransferMatrix_det (x : R) :
    (lucasTransferMatrix x).det = -x := by
  simp [lucasTransferMatrix, Matrix.det_fin_two_of]

/-- Exact Lucas trace-square difference between two disjoint `2 * m`-cycles and a single
`4 * m`-cycle over any commutative ring `R`. -/
theorem lucas_transfer_trace_identity (x : R) (m : ℕ) :
    ((lucasTransferMatrix x) ^ (2 * m)).trace ^ 2 -
      ((lucasTransferMatrix x) ^ (4 * m)).trace =
      2 * x ^ (2 * m) := by
  rw [show 4 * m = 2 * (2 * m) by omega, matrix_two_trace_double, lucasTransferMatrix_det]
  rw [pow_mul, neg_sq, ← pow_mul]

end TransferMatrices

/-! ## Section 2: Bounded Alternating-Cycle Causal Sets for Every `m` -/

/-- Construct a `BoundedCausalSet` on `Fin (n + 2)` by adjoining bottom `0` and top `n + 1`
to any strict partial order `R` on `Fin n`. -/
def boundedOfInterior {n : ℕ} (R : Fin n → Fin n → Prop)
    (irreflR : ∀ a, ¬ R a a)
    (transR : ∀ {a b c}, R a b → R b c → R a c) :
    BoundedCausalSet (Fin (n + 2)) where
  before := addBoundsRel R
  irrefl := by
    rintro a (⟨h0, hpos⟩ | ⟨hlt, htop⟩ | ⟨ha, _, hR⟩)
    · omega
    · omega
    · exact irreflR _ hR
  trans := by
    intro a b c hab hbc
    have ham : a.val < n + 1 := by
      rcases hab with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩ <;> omega
    have hb0 : 0 < b.val := by
      rcases hab with ⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩ <;> omega
    have hbm : b.val < n + 1 := by
      rcases hbc with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩ <;> omega
    have hc0 : 0 < c.val := by
      rcases hbc with ⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩ <;> omega
    by_cases ha0 : a.val = 0
    · exact Or.inl ⟨ha0, hc0⟩
    · by_cases hct : c.val = n + 1
      · exact Or.inr (Or.inl ⟨ham, hct⟩)
      · rcases hab with ⟨h0, _⟩ | ⟨_, htop⟩ | ⟨ha, hb, hRab⟩
        · omega
        · omega
        · rcases hbc with ⟨h0, _⟩ | ⟨_, htop⟩ | ⟨_, hc, hRbc⟩
          · omega
          · omega
          · exact Or.inr (Or.inr ⟨ha, hc, transR hRab hRbc⟩)
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := ⟨n + 1, by omega⟩
  bot_before := by
    intro x hx
    refine Or.inl ⟨rfl, ?_⟩
    by_contra h
    exact hx (Fin.ext (by simp only [Fin.val_zero]; omega))
  before_top := by
    intro x hx
    refine Or.inr (Or.inl ⟨?_, rfl⟩)
    have hlt := x.isLt
    by_contra h
    exact hx (Fin.ext (by dsimp; omega))

/-- Interior height-2 bipartite relation on `Fin (4 * m)` parameterized by a permutation
`σ` of `Fin (2 * m)`: lower vertex `i` precedes upper vertices `i` and `σ i`. -/
def cycleInterior (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) (a b : Fin (4 * m)) : Prop :=
  ∃ (ha : a.val < 2 * m) (hb : 2 * m ≤ b.val),
    let i : Fin (2 * m) := ⟨a.val, ha⟩
    let j : Fin (2 * m) := ⟨b.val - 2 * m, by omega⟩
    j = i ∨ j = σ i

instance cycleInterior_decidable (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) :
    DecidableRel (cycleInterior m σ) := by
  intro a b
  unfold cycleInterior
  infer_instance

/-- Permutation of `Fin (2 * m)` rotating the lower half `0..m-1` and upper half `m..2*m-1`
independently, producing two disjoint alternating `2 * m`-cycles in `cycleInterior`. -/
def doubledRotation (m : ℕ) : Equiv.Perm (Fin (2 * m)) :=
  let e : Fin m ⊕ Fin m ≃ Fin (2 * m) :=
    finSumFinEquiv.trans (finCongr (by omega))
  (e.symm.trans ((finRotate m).sumCongr (finRotate m))).trans e

/-- Bounded alternating-cycle causal set on `4 * m + 2` events parameterized by `σ`. -/
def cyclePoset (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) :
    BoundedCausalSet (Fin (4 * m + 2)) :=
  boundedOfInterior (cycleInterior m σ)
    (by rintro a ⟨ha, hb, _⟩; omega)
    (by rintro a b c ⟨_, hb, _⟩ ⟨hb', _, _⟩; omega)

instance cyclePoset_decidable (m : ℕ) (σ : Equiv.Perm (Fin (2 * m))) :
    DecidableRel (cyclePoset m σ).before :=
  inferInstanceAs (DecidableRel (addBoundsRel (cycleInterior m σ)))

/-- Bounded single alternating `4 * m`-cycle causal set on `Fin (4 * m + 2)`. -/
abbrev cycleSinglePoset (m : ℕ) : BoundedCausalSet (Fin (4 * m + 2)) :=
  cyclePoset m (finRotate (2 * m))

/-- Bounded split pair of two alternating `2 * m`-cycles on `Fin (4 * m + 2)`. -/
abbrev cycleSplitPoset (m : ℕ) : BoundedCausalSet (Fin (4 * m + 2)) :=
  cyclePoset m (doubledRotation m)

private theorem finRotate_val {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    (finRotate n i).val = (i.val + 1) % n := by
  cases n with
  | zero => omega
  | succ r =>
    have hrot : finRotate (r + 1) i = i + 1 := by simp
    have h1 : (1 : Fin (r + 1)).val = 1 := by
      change 1 % (r + 1) = 1
      exact Nat.mod_eq_of_lt (by omega)
    rw [hrot, Fin.val_add, h1]

private theorem finRotate_no_fixed {n : ℕ} (hn : 2 ≤ n) (i : Fin n) :
    finRotate n i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [finRotate_val hn] at hv
  by_cases hlast : i.val + 1 < n
  · rw [Nat.mod_eq_of_lt hlast] at hv
    omega
  · have heq : i.val + 1 = n := by omega
    rw [heq, Nat.mod_self] at hv
    omega

private theorem doubledRotation_val {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    (doubledRotation m i).val =
      if i.val < m then (i.val + 1) % m else m + (i.val - m + 1) % m := by
  unfold doubledRotation
  simp only [Equiv.trans_apply, Equiv.symm_trans_apply, finCongr_symm, finCongr_apply,
    Fin.val_cast]
  by_cases h : i.val < m
  · have hsum : finSumFinEquiv.symm (Fin.cast (by omega : 2 * m = m + m) i) =
        Sum.inl ⟨i.val, h⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [finSumFinEquiv_apply_left]
    rw [hsum, Equiv.sumCongr_apply, Sum.map_inl, finSumFinEquiv_apply_left]
    simp only [h, ↓reduceIte, Fin.val_castAdd]
    exact finRotate_val hm ⟨i.val, h⟩
  · have hsum : finSumFinEquiv.symm (Fin.cast (by omega : 2 * m = m + m) i) =
        Sum.inr ⟨i.val - m, by omega⟩ := by
      apply finSumFinEquiv.injective
      rw [Equiv.apply_symm_apply]
      apply Fin.ext
      simp [finSumFinEquiv_apply_right]
      omega
    rw [hsum, Equiv.sumCongr_apply, Sum.map_inr, finSumFinEquiv_apply_right]
    simp only [h, ↓reduceIte, Fin.val_natAdd]
    rw [finRotate_val hm ⟨i.val - m, by omega⟩]

private theorem doubledRotation_no_fixed {m : ℕ} (hm : 2 ≤ m) (i : Fin (2 * m)) :
    doubledRotation m i ≠ i := by
  intro h
  have hv := congrArg Fin.val h
  rw [doubledRotation_val hm] at hv
  split_ifs at hv with hlt
  · by_cases h1 : i.val + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have heq : i.val + 1 = m := by omega
      rw [heq, Nat.mod_self] at hv; omega
  · by_cases h1 : i.val - m + 1 < m
    · rw [Nat.mod_eq_of_lt h1] at hv; omega
    · have heq : i.val - m + 1 = m := by omega
      rw [heq, Nat.mod_self] at hv; omega

/-! ## Section 3: Exact Global Observables for Every Fixed-Point-Free `σ` -/

private def loV (m : ℕ) (i : Fin (2 * m)) : Fin (4 * m) :=
  ⟨i.val, by omega⟩

private def hiV (m : ℕ) (j : Fin (2 * m)) : Fin (4 * m) :=
  ⟨2 * m + j.val, by omega⟩

private def embInt4 (m : ℕ) (x : Fin (4 * m)) : Fin (4 * m + 2) :=
  ⟨x.val + 1, by omega⟩

private theorem embInt4_inj {m : ℕ} : Function.Injective (embInt4 m) := by
  intro a b h
  have hv := congrArg Fin.val h
  exact Fin.ext (by dsimp [embInt4] at hv; omega)

private theorem loV_inj {m : ℕ} : Function.Injective (loV m) := by
  intro a b h
  have hv : (loV m a).val = (loV m b).val := congrArg Fin.val h
  exact Fin.ext hv

private theorem hiV_inj {m : ℕ} : Function.Injective (hiV m) := by
  intro a b h
  have hv : (hiV m a).val = (hiV m b).val := congrArg Fin.val h
  exact Fin.ext (by dsimp [hiV] at hv; omega)

private theorem cycleInterior_iff_lo_hi {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (i j : Fin (2 * m)) :
    cycleInterior m σ (loV m i) (hiV m j) ↔ j = i ∨ j = σ i := by
  unfold cycleInterior loV hiV
  constructor
  · rintro ⟨_, _, h⟩
    have hj : (⟨2 * m + j.val - 2 * m, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by simp)
    simpa [hj] using h
  · intro h
    refine ⟨i.isLt, by dsimp; omega, ?_⟩
    have hj : (⟨2 * m + j.val - 2 * m, by omega⟩ : Fin (2 * m)) = j := Fin.ext (by simp)
    simpa [hj] using h

private theorem cycleInterior_outDeg {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i, σ i ≠ i) (a : Fin (4 * m)) :
    outDeg (cycleInterior m σ) a = if a.val < 2 * m then 2 else 0 := by
  unfold outDeg
  split_ifs with ha
  · let i : Fin (2 * m) := ⟨a.val, ha⟩
    have hset : (Finset.univ.filter fun b : Fin (4 * m) => cycleInterior m σ a b) =
        {hiV m i, hiV m (σ i)} := by
      ext b
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨_, hb, h⟩
        let j : Fin (2 * m) := ⟨b.val - 2 * m, by omega⟩
        have hbj : b = hiV m j := Fin.ext (by dsimp [hiV, j]; omega)
        rcases h with hji | hjs
        · left; rw [hbj]; exact congrArg (hiV m) hji
        · right; rw [hbj]; exact congrArg (hiV m) hjs
      · rintro (rfl | rfl)
        · exact ⟨ha, by dsimp [hiV]; omega, Or.inl (Fin.ext (by dsimp [hiV, i]; omega))⟩
        · exact ⟨ha, by dsimp [hiV]; omega, Or.inr (Fin.ext (by dsimp [hiV, i]; omega))⟩
    rw [hset, Finset.card_pair]
    intro heq
    exact hσ i (hiV_inj heq).symm
  · apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    rintro b _ ⟨ha', _, _⟩
    exact ha ha'

private theorem cycleInterior_inDeg {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i, σ i ≠ i) (b : Fin (4 * m)) :
    inDeg (cycleInterior m σ) b = if b.val < 2 * m then 0 else 2 := by
  unfold inDeg
  split_ifs with hb
  · apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    rintro a _ ⟨_, hb', _⟩
    omega
  · let j : Fin (2 * m) := ⟨b.val - 2 * m, by omega⟩
    have hset : (Finset.univ.filter fun a : Fin (4 * m) => cycleInterior m σ a b) =
        {loV m j, loV m (σ.symm j)} := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton]
      constructor
      · rintro ⟨ha, _, h⟩
        let i : Fin (2 * m) := ⟨a.val, ha⟩
        have hai : a = loV m i := Fin.ext rfl
        rcases h with hji | hjs
        · left; rw [hai]; exact congrArg (loV m) hji.symm
        · right
          have hjs' : j = σ i := hjs
          have his : i = σ.symm j := by rw [hjs', Equiv.symm_apply_apply]
          rw [hai, his]
      · rintro (rfl | rfl)
        · exact ⟨j.isLt, by omega, Or.inl rfl⟩
        · refine ⟨(σ.symm j).isLt, by omega, Or.inr ?_⟩
          exact (Equiv.apply_symm_apply σ j).symm
    rw [hset, Finset.card_pair]
    intro heq
    have hinv : σ.symm j = j := (loV_inj heq).symm
    exact hσ (σ.symm j) (by rw [Equiv.apply_symm_apply, hinv])

private theorem cycleInterior_edge_card {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i, σ i ≠ i) :
    (Finset.univ.filter fun p : Fin (4 * m) × Fin (4 * m) => cycleInterior m σ p.1 p.2).card =
      4 * m := by
  rw [Finset.card_filter, Fintype.sum_prod_type]
  have hrow : ∀ a : Fin (4 * m),
      (∑ b : Fin (4 * m), if cycleInterior m σ a b then 1 else 0) =
        if a.val < 2 * m then 2 else 0 := by
    intro a
    rw [← Finset.card_filter]
    exact cycleInterior_outDeg σ hσ a
  simp_rw [hrow, Finset.sum_ite, Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  have hlo : (Finset.univ.filter fun a : Fin (4 * m) => a.val < 2 * m) =
      (Finset.univ : Finset (Fin (2 * m))).image (loV m) := by
    ext a
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro ha; exact ⟨⟨a.val, ha⟩, Fin.ext rfl⟩
    · rintro ⟨i, rfl⟩; exact i.isLt
  rw [hlo, Finset.card_image_of_injective _ loV_inj, Finset.card_univ, Fintype.card_fin]
  omega

private theorem cycleInterior_no_chain3 {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (a b c : Fin (4 * m)) :
    ¬ (cycleInterior m σ a b ∧ cycleInterior m σ b c) := by
  rintro ⟨⟨_, hb, _⟩, ⟨hb', _, _⟩⟩
  omega

private theorem cycleInterior_intervalPoints_empty {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (a b : Fin (4 * m)) :
    intervalPoints (cycleInterior m σ) a b = ∅ := by
  apply Finset.filter_eq_empty_iff.mpr
  intro z _ hz
  exact cycleInterior_no_chain3 σ a z b hz

private theorem cycleInterior_intervalAbundance {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i, σ i ≠ i) (k : ℕ) :
    intervalAbundance (cycleInterior m σ) k = if k = 0 then 4 * m else 0 := by
  unfold intervalAbundance
  simp_rw [cycleInterior_intervalPoints_empty, Finset.card_empty]
  split_ifs with hk
  · subst hk
    simpa using cycleInterior_edge_card σ hσ
  · apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    rintro p _ ⟨_, h0⟩
    exact hk h0.symm

/-- Exact Benincasa-Dowker interval abundance formula for every fixed-point-free
alternating-cycle bounded causal set `cyclePoset m σ` (`2 <= m`, height-two interior with
four-event maximal chains), and universal Benincasa-Dowker `intervalAction` agreement between
`cycleSinglePoset m` and `cycleSplitPoset m`. -/
theorem cycle_poset_interval_abundance_and_action_exact (m : ℕ) (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin (2 * m))) (hσ : ∀ i, σ i ≠ i) :
    (∀ j, intervalAbundance (cyclePoset m σ).before j =
      if j = 0 then 8 * m else if j = 2 then 4 * m else if j = 4 * m then 1 else 0) ∧
    (∀ v c, intervalAction (cycleSinglePoset m) v c = intervalAction (cycleSplitPoset m) v c) := by
  have hformula : ∀ (τ : Equiv.Perm (Fin (2 * m))), (∀ i, τ i ≠ i) → ∀ j,
      intervalAbundance (cyclePoset m τ).before j =
        if j = 0 then 8 * m else if j = 2 then 4 * m else if j = 4 * m then 1 else 0 := by
    intro τ hτ j
    change intervalAbundance (addBoundsRel (cycleInterior m τ)) j = _
    have hlo_card : (Finset.univ.filter fun a : Fin (4 * m) => a.val < 2 * m).card = 2 * m := by
      have hlo : (Finset.univ.filter fun a : Fin (4 * m) => a.val < 2 * m) =
          (Finset.univ : Finset (Fin (2 * m))).image (loV m) := by
        ext a
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun ha => ⟨⟨a.val, ha⟩, Fin.ext rfl⟩, fun ⟨i, hi⟩ => hi ▸ i.isLt⟩
      rw [hlo, Finset.card_image_of_injective _ loV_inj, Finset.card_univ, Fintype.card_fin]
    have hhi_card : (Finset.univ.filter fun a : Fin (4 * m) => ¬ a.val < 2 * m).card = 2 * m := by
      have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (4 * m))))
        (fun a : Fin (4 * m) => a.val < 2 * m)
      rw [Finset.card_univ, Fintype.card_fin, hlo_card] at htot
      omega
    by_cases hlt : j < 4 * m
    · rw [intervalAbundance_addBounds_lt (cycleInterior m τ) hlt,
        cycleInterior_intervalAbundance τ hτ]
      simp_rw [cycleInterior_inDeg τ hτ, cycleInterior_outDeg τ hτ]
      by_cases hj0 : j = 0
      · subst hj0
        have h1 : (Finset.univ.filter fun a : Fin (4 * m) => (if a.val < 2 * m then 0 else 2) = 0) =
            Finset.univ.filter fun a : Fin (4 * m) => a.val < 2 * m := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [*]
        have h2 : (Finset.univ.filter fun a : Fin (4 * m) => (if a.val < 2 * m then 2 else 0) = 0) =
            Finset.univ.filter fun a : Fin (4 * m) => ¬ a.val < 2 * m := by
          ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [*]
        rw [h1, h2, hlo_card, hhi_card]
        simp; omega
      · by_cases hj2 : j = 2
        · subst hj2
          have h1 : (Finset.univ.filter fun a : Fin (4 * m) => (if a.val < 2 * m then 0 else 2) = 2) =
              Finset.univ.filter fun a : Fin (4 * m) => ¬ a.val < 2 * m := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [*]
          have h2 : (Finset.univ.filter fun a : Fin (4 * m) => (if a.val < 2 * m then 2 else 0) = 2) =
              Finset.univ.filter fun a : Fin (4 * m) => a.val < 2 * m := by
            ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; split_ifs <;> simp [*]
          rw [h1, h2, hlo_card, hhi_card]
          simp; omega
        · have h1 : (Finset.univ.filter fun a : Fin (4 * m) => (if a.val < 2 * m then 0 else 2) = j) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr; intro a _; split_ifs <;> omega
          have h2 : (Finset.univ.filter fun a : Fin (4 * m) => (if a.val < 2 * m then 2 else 0) = j) = ∅ := by
            apply Finset.filter_eq_empty_iff.mpr; intro a _; split_ifs <;> omega
          rw [h1, h2]
          simp [hj0, hj2, show j ≠ 4 * m by omega]
    · have hpts_le : ∀ a b : Fin (4 * m + 2),
          (intervalPoints (addBoundsRel (cycleInterior m τ)) a b).card ≤ 4 * m := by
        intro a b
        have hsub : intervalPoints (addBoundsRel (cycleInterior m τ)) a b ⊆
            (Finset.univ : Finset (Fin (4 * m))).image (embInt4 m) := by
          intro z hz
          simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hz
          have hz0 : 0 < z.val := by
            rcases hz.1 with ⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩ <;> omega
          have hzm : z.val < 4 * m + 1 := by
            rcases hz.2 with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩ <;> omega
          exact Finset.mem_image.mpr ⟨⟨z.val - 1, by omega⟩, Finset.mem_univ _,
            Fin.ext (by dsimp [embInt4]; omega)⟩
        calc
          (intervalPoints (addBoundsRel (cycleInterior m τ)) a b).card
              ≤ ((Finset.univ : Finset (Fin (4 * m))).image (embInt4 m)).card :=
            Finset.card_le_card hsub
          _ = 4 * m := by
            rw [Finset.card_image_of_injective _ embInt4_inj, Finset.card_univ, Fintype.card_fin]
      by_cases hjeq : j = 4 * m
      · subst hjeq
        have hj0 : 4 * m ≠ 0 := by omega
        have hj2 : 4 * m ≠ 2 := by omega
        unfold intervalAbundance
        simp only [hj0, hj2, ↓reduceIte]
        have hpair : (Finset.univ.filter fun p : Fin (4 * m + 2) × Fin (4 * m + 2) =>
            addBoundsRel (cycleInterior m τ) p.1 p.2 ∧
              (intervalPoints (addBoundsRel (cycleInterior m τ)) p.1 p.2).card = 4 * m) =
            {(0, ⟨4 * m + 1, by omega⟩)} := by
          ext ⟨a, b⟩
          simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton,
            Prod.mk.injEq]
          constructor
          · rintro ⟨hab, hcard⟩
            have hsub : intervalPoints (addBoundsRel (cycleInterior m τ)) a b ⊆
                (Finset.univ : Finset (Fin (4 * m))).image (embInt4 m) := by
              intro z hz
              simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hz
              have hz0 : 0 < z.val := by
                rcases hz.1 with ⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩ <;> omega
              have hzm : z.val < 4 * m + 1 := by
                rcases hz.2 with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩ <;> omega
              exact Finset.mem_image.mpr ⟨⟨z.val - 1, by omega⟩, Finset.mem_univ _,
                Fin.ext (by dsimp [embInt4]; omega)⟩
            have heq_set : intervalPoints (addBoundsRel (cycleInterior m τ)) a b =
                (Finset.univ : Finset (Fin (4 * m))).image (embInt4 m) := by
              apply Finset.eq_of_subset_of_card_le hsub
              rw [Finset.card_image_of_injective _ embInt4_inj, Finset.card_univ, Fintype.card_fin,
                hcard]
            have ha0 : a = 0 := by
              by_contra hne
              have ham : a.val < 4 * m + 1 := by
                rcases hab with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩ <;> omega
              have hapos : 1 ≤ a.val := by
                have : a.val ≠ 0 := fun h => hne (Fin.ext h)
                omega
              have hmem : a ∈ intervalPoints (addBoundsRel (cycleInterior m τ)) a b := by
                rw [heq_set]
                exact Finset.mem_image.mpr ⟨⟨a.val - 1, by omega⟩, Finset.mem_univ _,
                  Fin.ext (by dsimp [embInt4]; omega)⟩
              have haa : addBoundsRel (cycleInterior m τ) a a :=
                (Finset.mem_filter.mp hmem).2.1
              exact (cyclePoset m τ).irrefl a haa
            have hbtop : b = ⟨4 * m + 1, by omega⟩ := by
              by_contra hne
              have hb0 : 0 < b.val := by
                rcases hab with ⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩ <;> omega
              have hble : b.val ≤ 4 * m := by
                have hlt' := b.isLt
                have : b.val ≠ 4 * m + 1 := fun h => hne (Fin.ext h)
                omega
              have hmem : b ∈ intervalPoints (addBoundsRel (cycleInterior m τ)) a b := by
                rw [heq_set]
                exact Finset.mem_image.mpr ⟨⟨b.val - 1, by omega⟩, Finset.mem_univ _,
                  Fin.ext (by dsimp [embInt4]; omega)⟩
              have hbb : addBoundsRel (cycleInterior m τ) b b :=
                (Finset.mem_filter.mp hmem).2.2
              exact (cyclePoset m τ).irrefl b hbb
            exact ⟨ha0, hbtop⟩
          · rintro ⟨rfl, rfl⟩
            refine ⟨Or.inl ⟨rfl, by dsimp; omega⟩, ?_⟩
            have hset : intervalPoints (addBoundsRel (cycleInterior m τ)) 0 ⟨4 * m + 1, by omega⟩ =
                (Finset.univ : Finset (Fin (4 * m))).image (embInt4 m) := by
              ext z
              simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_image]
              constructor
              · rintro ⟨h1, h2⟩
                have hz0 : 0 < z.val := by
                  rcases h1 with ⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩ <;> omega
                have hzm : z.val < 4 * m + 1 := by
                  rcases h2 with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩ <;> omega
                exact ⟨⟨z.val - 1, by omega⟩, Fin.ext (by dsimp [embInt4]; omega)⟩
              · rintro ⟨x, rfl⟩
                exact ⟨Or.inl ⟨rfl, by dsimp [embInt4]; omega⟩,
                  Or.inr (Or.inl ⟨by dsimp [embInt4]; omega, rfl⟩)⟩
            rw [hset, Finset.card_image_of_injective _ embInt4_inj, Finset.card_univ, Fintype.card_fin]
        rw [hpair, Finset.card_singleton]
      · have hjgt : 4 * m < j := by omega
        unfold intervalAbundance
        simp only [show j ≠ 0 by omega, show j ≠ 2 by omega, hjeq, ↓reduceIte]
        apply Finset.card_eq_zero.mpr
        apply Finset.filter_eq_empty_iff.mpr
        rintro p _ ⟨_, hcard⟩
        have := hpts_le p.1 p.2
        omega
  refine ⟨hformula σ hσ, fun v c => ?_⟩
  unfold intervalAction
  apply congrArg (v * (4 * m + 2 : ℕ) + ·)
  apply Finset.sum_congr rfl
  intro j _
  have h1 := hformula (finRotate (2 * m)) (finRotate_no_fixed (by omega)) j
  have h2 := hformula (doubledRotation m) (doubledRotation_no_fixed hm) j
  rw [h1, h2]

/-- Exact chain histogram polynomial formula for every fixed-point-free alternating-cycle
bounded causal set `cyclePoset m σ`. -/
theorem cycle_poset_chain_histogram_exact (m : ℕ)
    (σ : Equiv.Perm (Fin (2 * m))) (hσ : ∀ i, σ i ≠ i) (j : ℕ) :
    chainHistogram (cyclePoset m σ).before j =
      ((1 + Polynomial.X) ^ 2 *
        (1 + Polynomial.C (4 * m) * Polynomial.X +
          Polynomial.C (4 * m) * Polynomial.X ^ 2)).coeff j := by
  have hpoly :
      ((1 + Polynomial.X) ^ 2 *
        (1 + Polynomial.C (4 * m) * Polynomial.X +
          Polynomial.C (4 * m) * Polynomial.X ^ 2)).coeff j =
        match j with
        | 0 => 1
        | 1 => 4 * m + 2
        | 2 => 12 * m + 1
        | 3 => 12 * m
        | 4 => 4 * m
        | _ => 0 := by
    have hexp :
        (1 + Polynomial.X : Polynomial ℕ) ^ 2 *
          (1 + Polynomial.C (4 * m) * Polynomial.X + Polynomial.C (4 * m) * Polynomial.X ^ 2) =
        Polynomial.C 1 + Polynomial.C (4 * m + 2) * Polynomial.X +
          Polynomial.C (12 * m + 1) * Polynomial.X ^ 2 +
          Polynomial.C (12 * m) * Polynomial.X ^ 3 +
          Polynomial.C (4 * m) * Polynomial.X ^ 4 := by
      simp only [map_add, map_mul, map_one, map_ofNat]
      ring
    rw [hexp]
    simp only [Polynomial.coeff_add, Polynomial.coeff_C_mul, Polynomial.coeff_C,
      Polynomial.coeff_X_pow, Polynomial.coeff_X]
    rcases j with _ | _ | _ | _ | _ | k <;> simp
  rw [hpoly]
  have hedge := cycleInterior_edge_card σ hσ
  have hno3 : (Finset.univ.filter fun t : Fin (4 * m) × Fin (4 * m) × Fin (4 * m) =>
      cycleInterior m σ t.1 t.2.1 ∧ cycleInterior m σ t.2.1 t.2.2).card = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    rintro ⟨a, b, c⟩ _ h
    exact cycleInterior_no_chain3 σ a b c h
  have hno5 : chainWords (addBoundsRel (cycleInterior m σ)) 5 = ∅ := by
    apply Finset.eq_empty_iff_forall_notMem.mpr
    intro w hw
    rw [mem_chainWords] at hw
    rcases hw with ⟨hlen, hch⟩
    rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, _ | ⟨a4, rest⟩⟩⟩⟩⟩
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp at hlen
    · simp only [List.isChain_cons_cons] at hch
      rcases hch with ⟨h01, h12, h23, h34, _⟩
      have h1pos : 0 < a1.val := by rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩ <;> omega
      have h2pos : 0 < a2.val := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩ <;> omega
      have h3pos : 0 < a3.val := by rcases h23 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩ <;> omega
      have h1lt : a1.val < 4 * m + 1 := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> omega
      have h2lt : a2.val < 4 * m + 1 := by rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> omega
      have h3lt : a3.val < 4 * m + 1 := by rcases h34 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> omega
      rcases h12 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r12⟩
      · omega
      · omega
      · rcases h23 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r23⟩
        · omega
        · omega
        · exact cycleInterior_no_chain3 σ _ _ _ ⟨r12, r23⟩
  change chainHistogram (addBoundsRel (cycleInterior m σ)) j = _
  rcases j with _ | _ | _ | _ | _ | k
  · unfold chainHistogram chainWords; rfl
  · unfold chainHistogram
    have h1 : chainWords (addBoundsRel (cycleInterior m σ)) 1 =
        (Finset.univ : Finset (Fin (4 * m + 2))).image (fun x => [x]) := by
      ext w
      rw [mem_chainWords]
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlen, _⟩
        rcases w with _ | ⟨x, _ | _⟩
        · simp at hlen
        · exact ⟨x, rfl⟩
        · simp at hlen
      · rintro ⟨x, rfl⟩
        exact ⟨rfl, List.isChain_singleton x⟩
    change (chainWords (addBoundsRel (cycleInterior m σ)) 1).card = 4 * m + 2
    rw [h1, Finset.card_image_of_injective _ (fun _ _ h => List.cons.inj h |>.1),
      Finset.card_univ, Fintype.card_fin]
  · change chainHistogram (addBoundsRel (cycleInterior m σ)) 2 = 12 * m + 1
    rw [chainHistogram_addBounds_two, hedge]
    omega
  · change chainHistogram (addBoundsRel (cycleInterior m σ)) 3 = 12 * m
    rw [chainHistogram_addBounds_three, hno3, hedge]
    omega
  · change (chainWords (addBoundsRel (cycleInterior m σ)) 4).card = 4 * m
    let E := Finset.univ.filter fun p : Fin (4 * m) × Fin (4 * m) => cycleInterior m σ p.1 p.2
    have h4 : chainWords (addBoundsRel (cycleInterior m σ)) 4 =
        E.image (fun p => [0, embInt4 m p.1, embInt4 m p.2, ⟨4 * m + 1, by omega⟩]) := by
      ext w
      rw [mem_chainWords]
      simp only [E, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨hlen, hch⟩
        rcases w with _ | ⟨a0, _ | ⟨a1, _ | ⟨a2, _ | ⟨a3, rest⟩⟩⟩⟩
        · simp at hlen
        · simp at hlen
        · simp at hlen
        · simp at hlen
        · have hrest : rest = [] := by
            cases rest with
            | nil => rfl
            | cons _ _ => simp at hlen
          subst hrest
          simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hch
          rcases hch with ⟨h01, h12, h23⟩
          have h1pos : 0 < a1.val := by rcases h01 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩ <;> omega
          have h2pos : 0 < a2.val := by rcases h12 with ⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩ <;> omega
          have h1lt : a1.val < 4 * m + 1 := by rcases h12 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> omega
          have h2lt : a2.val < 4 * m + 1 := by rcases h23 with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> omega
          have ha0 : a0 = 0 := by
            by_contra hne
            have h0pos : 0 < a0.val := by
              have : a0.val ≠ 0 := fun h => hne (Fin.ext h)
              omega
            rcases h01 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r01⟩
            · omega
            · omega
            · rcases h12 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r12⟩
              · omega
              · omega
              · exact cycleInterior_no_chain3 σ _ _ _ ⟨r01, r12⟩
          have ha3 : a3 = ⟨4 * m + 1, by omega⟩ := by
            by_contra hne
            have h3lt : a3.val < 4 * m + 1 := by
              have hlt := a3.isLt
              have : a3.val ≠ 4 * m + 1 := fun h => hne (Fin.ext h)
              omega
            rcases h12 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r12⟩
            · omega
            · omega
            · rcases h23 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r23⟩
              · omega
              · omega
              · exact cycleInterior_no_chain3 σ _ _ _ ⟨r12, r23⟩
          rcases h12 with ⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, r12⟩
          · omega
          · omega
          · refine ⟨(⟨a1.val - 1, by omega⟩, ⟨a2.val - 1, by omega⟩), r12, ?_⟩
            rw [ha0, ha3]
            congr 1
            · congr 1
              · exact Fin.ext (by dsimp [embInt4]; omega)
              · congr 1
                exact Fin.ext (by dsimp [embInt4]; omega)
      · rintro ⟨⟨p1, p2⟩, hp, rfl⟩
        refine ⟨rfl, ?_⟩
        simp only [List.isChain_cons_cons, List.isChain_singleton, and_true]
        refine ⟨Or.inl ⟨rfl, by dsimp [embInt4]; omega⟩,
          Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
            ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩, ?_⟩),
          Or.inr (Or.inl ⟨by dsimp [embInt4]; omega, rfl⟩)⟩
        simpa [embInt4] using hp
    rw [h4, Finset.card_image_of_injective]
    · exact hedge
    · intro p q h
      simp only [List.cons.injEq, true_and, and_true] at h
      exact Prod.ext (embInt4_inj h.1) (embInt4_inj h.2)
  · change chainHistogram (addBoundsRel (cycleInterior m σ)) (k + 5) = 0
    have h5k : chainWords (addBoundsRel (cycleInterior m σ)) (5 + k) = ∅ :=
      chainWords_empty_above (addBoundsRel (cycleInterior m σ)) hno5 k
    have heq : k + 5 = 5 + k := by omega
    rw [heq, chainHistogram, h5k, Finset.card_empty]

private theorem addBoundsRel_outDeg_bot {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    outDeg (addBoundsRel R) 0 = n + 1 := by
  unfold outDeg
  have h : (Finset.univ.filter fun y : Fin (n + 2) => addBoundsRel R 0 y) =
      Finset.univ.erase 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨⟨hge, _⟩, _, _⟩)
      · exact ⟨fun h => by rw [h] at hpos; exact Nat.lt_irrefl 0 hpos, trivial⟩
      · exact ⟨fun h => by rw [h] at htop; simp at htop, trivial⟩
      · simp at hge
    · rintro ⟨hne, _⟩
      exact Or.inl ⟨rfl, Nat.pos_of_ne_zero (fun h => hne (Fin.ext h))⟩
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem addBoundsRel_inDeg_bot {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    inDeg (addBoundsRel R) 0 = 0 := by
  unfold inDeg
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  have h0 : (0 : Fin (n + 2)).val = 0 := rfl
  rintro y _ (⟨_, hpos⟩ | ⟨_, htop⟩ | ⟨_, ⟨hge, _⟩, _⟩) <;> omega

private theorem addBoundsRel_outDeg_top {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    outDeg (addBoundsRel R) ⟨n + 1, by omega⟩ = 0 := by
  unfold outDeg
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  have ht : (⟨n + 1, by omega⟩ : Fin (n + 2)).val = n + 1 := rfl
  rintro y _ (⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩) <;> omega

private theorem addBoundsRel_inDeg_top {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    inDeg (addBoundsRel R) ⟨n + 1, by omega⟩ = n + 1 := by
  unfold inDeg
  have h : (Finset.univ.filter fun y : Fin (n + 2) => addBoundsRel R y ⟨n + 1, by omega⟩) =
      Finset.univ.erase ⟨n + 1, by omega⟩ := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
    constructor
    · rintro (⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, hle⟩, _, _⟩)
      · exact ⟨fun h => by rw [h] at h0; simp at h0, trivial⟩
      · exact ⟨fun h => by rw [h] at hlt; simp at hlt, trivial⟩
      · exact ⟨fun h => by rw [h] at hle; simp at hle, trivial⟩
    · rintro ⟨hne, _⟩
      have hlt := y.isLt
      have hne' : y.val ≠ n + 1 := fun h => hne (Fin.ext h)
      exact Or.inr (Or.inl ⟨by omega, rfl⟩)
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem addBoundsRel_outDeg_int {m : ℕ} (R : Fin (4 * m) → Fin (4 * m) → Prop)
    [DecidableRel R] (x : Fin (4 * m)) :
    outDeg (addBoundsRel R) (embInt4 m x) = outDeg R x + 1 := by
  unfold outDeg
  let topPt : Fin (4 * m + 2) := ⟨4 * m + 1, by omega⟩
  have h : (Finset.univ.filter fun y : Fin (4 * m + 2) => addBoundsRel R (embInt4 m x) y) =
      insert topPt ((Finset.univ.filter fun z : Fin (4 * m) => R x z).image (embInt4 m)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, htop⟩ | ⟨_, hb, hR⟩)
      · dsimp [embInt4] at h0; omega
      · left; exact Fin.ext htop
      · right
        refine ⟨⟨y.val - 1, by omega⟩, ?_, Fin.ext (by dsimp [embInt4]; omega)⟩
        simpa [embInt4] using hR
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact Or.inr (Or.inl ⟨by dsimp [embInt4]; omega, rfl⟩)
      · exact Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
          ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩, by simpa [embInt4] using hz⟩)
  have hnotmem : topPt ∉ (Finset.univ.filter fun z : Fin (4 * m) => R x z).image (embInt4 m) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨z, _, hz⟩
    have hv := congrArg Fin.val hz
    dsimp [embInt4, topPt] at hv
    omega
  rw [h, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ embInt4_inj]

private theorem addBoundsRel_inDeg_int {m : ℕ} (R : Fin (4 * m) → Fin (4 * m) → Prop)
    [DecidableRel R] (x : Fin (4 * m)) :
    inDeg (addBoundsRel R) (embInt4 m x) = inDeg R x + 1 := by
  unfold inDeg
  have h : (Finset.univ.filter fun y : Fin (4 * m + 2) => addBoundsRel R y (embInt4 m x)) =
      insert (0 : Fin (4 * m + 2))
        ((Finset.univ.filter fun z : Fin (4 * m) => R z x).image (embInt4 m)) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · rintro (⟨h0, _⟩ | ⟨_, htop⟩ | ⟨ha, _, hR⟩)
      · left; exact Fin.ext h0
      · dsimp [embInt4] at htop; omega
      · right
        refine ⟨⟨y.val - 1, by omega⟩, ?_, Fin.ext (by dsimp [embInt4]; omega)⟩
        simpa [embInt4] using hR
    · rintro (rfl | ⟨z, hz, rfl⟩)
      · exact Or.inl ⟨rfl, by dsimp [embInt4]; omega⟩
      · exact Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
          ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩, by simpa [embInt4] using hz⟩)
  have hnotmem : (0 : Fin (4 * m + 2)) ∉
      (Finset.univ.filter fun z : Fin (4 * m) => R z x).image (embInt4 m) := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨z, _, hz⟩
    have hv := congrArg Fin.val hz
    dsimp [embInt4] at hv
    omega
  rw [h, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ embInt4_inj]

/-- Exact full degree profile of every fixed-point-free alternating-cycle bounded causal
set `cyclePoset m σ` (independent of `σ`). -/
theorem cycle_poset_degree_profile_exact (m : ℕ) (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i, σ i ≠ i) :
    degreeProfile (cyclePoset m σ).before =
      {(4 * m + 1, 0), (0, 4 * m + 1)} +
        Multiset.replicate (2 * m) (3, 1) +
        Multiset.replicate (2 * m) (1, 3) := by
  unfold degreeProfile
  change ((Finset.univ : Finset (Fin (4 * m + 2))).val.map fun x =>
    (outDeg (addBoundsRel (cycleInterior m σ)) x,
     inDeg (addBoundsRel (cycleInterior m σ)) x)) = _
  let botPt : Fin (4 * m + 2) := 0
  let topPt : Fin (4 * m + 2) := ⟨4 * m + 1, by omega⟩
  let loSet : Finset (Fin (4 * m + 2)) :=
    (Finset.univ : Finset (Fin (2 * m))).image (fun i => embInt4 m (loV m i))
  let hiSet : Finset (Fin (4 * m + 2)) :=
    (Finset.univ : Finset (Fin (2 * m))).image (fun i => embInt4 m (hiV m i))
  have huniv : (Finset.univ : Finset (Fin (4 * m + 2))) =
      {botPt, topPt} ∪ (loSet ∪ hiSet) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton,
      loSet, hiSet, Finset.mem_image, true_and, true_iff]
    by_cases h0 : x.val = 0
    · left; left; exact Fin.ext h0
    · by_cases htop : x.val = 4 * m + 1
      · left; right; exact Fin.ext htop
      · right
        by_cases hmid : x.val - 1 < 2 * m
        · left
          exact ⟨⟨x.val - 1, hmid⟩, Fin.ext (by dsimp [embInt4, loV]; omega)⟩
        · right
          have hxlt := x.isLt
          exact ⟨⟨x.val - 1 - 2 * m, by omega⟩, Fin.ext (by dsimp [embInt4, hiV]; omega)⟩
  have hdisj_lh : Disjoint loSet hiSet := by
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    dsimp [embInt4, loV, hiV] at hv
    omega
  have hdisj_bt : Disjoint ({botPt, topPt} : Finset (Fin (4 * m + 2))) (loSet ∪ hiSet) := by
    rw [Finset.disjoint_left]
    intro x hbt hint
    simp only [Finset.mem_insert, Finset.mem_singleton] at hbt
    rcases Finset.mem_union.mp hint with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases hbt with h | h <;> (have hv := congrArg Fin.val h; dsimp [embInt4, loV, botPt, topPt] at hv; omega)
    · rcases Finset.mem_image.mp h2 with ⟨i, _, rfl⟩
      rcases hbt with h | h <;> (have hv := congrArg Fin.val h; dsimp [embInt4, hiV, botPt, topPt] at hv; omega)
  have hbt_ne : botPt ≠ topPt := by
    intro h
    have hv := congrArg Fin.val h
    dsimp [botPt, topPt] at hv
    omega
  have huniv_val : (Finset.univ : Finset (Fin (4 * m + 2))).val =
      ({botPt, topPt} : Finset (Fin (4 * m + 2))).val + loSet.val + hiSet.val := by
    rw [huniv, ← Finset.disjUnion_eq_union _ _ hdisj_bt, Finset.disjUnion_val,
      ← Finset.disjUnion_eq_union _ _ hdisj_lh, Finset.disjUnion_val, add_assoc]
  rw [huniv_val, Multiset.map_add, Multiset.map_add]
  have hbt_map : (({botPt, topPt} : Finset (Fin (4 * m + 2))).val.map fun x =>
      (outDeg (addBoundsRel (cycleInterior m σ)) x,
       inDeg (addBoundsRel (cycleInterior m σ)) x)) =
      {(4 * m + 1, 0), (0, 4 * m + 1)} := by
    rw [Finset.insert_val_of_notMem (by simp [hbt_ne]), Finset.singleton_val,
      Multiset.map_cons, Multiset.map_singleton]
    dsimp only [botPt, topPt]
    rw [addBoundsRel_outDeg_bot, addBoundsRel_inDeg_bot,
      addBoundsRel_outDeg_top, addBoundsRel_inDeg_top]
    rfl
  have hlo_map : (loSet.val.map fun x =>
      (outDeg (addBoundsRel (cycleInterior m σ)) x,
       inDeg (addBoundsRel (cycleInterior m σ)) x)) =
      Multiset.replicate (2 * m) (3, 1) := by
    have hconst : ∀ x ∈ loSet.val,
        (outDeg (addBoundsRel (cycleInterior m σ)) x,
         inDeg (addBoundsRel (cycleInterior m σ)) x) = (3, 1) := by
      intro x hx
      rcases Finset.mem_image.mp (show x ∈ loSet from hx) with ⟨i, _, rfl⟩
      rw [addBoundsRel_outDeg_int, addBoundsRel_inDeg_int,
        cycleInterior_outDeg σ hσ, cycleInterior_inDeg σ hσ]
      simp [loV, i.isLt]
    rw [Multiset.map_congr rfl hconst, Multiset.map_const']
    have hcard : loSet.card = 2 * m := by
      dsimp only [loSet]
      rw [Finset.card_image_of_injective _ (fun _ _ h => loV_inj (embInt4_inj h)),
        Finset.card_univ, Fintype.card_fin]
    change Multiset.replicate loSet.card (3, 1) = Multiset.replicate (2 * m) (3, 1)
    rw [hcard]
  have hhi_map : (hiSet.val.map fun x =>
      (outDeg (addBoundsRel (cycleInterior m σ)) x,
       inDeg (addBoundsRel (cycleInterior m σ)) x)) =
      Multiset.replicate (2 * m) (1, 3) := by
    have hconst : ∀ x ∈ hiSet.val,
        (outDeg (addBoundsRel (cycleInterior m σ)) x,
         inDeg (addBoundsRel (cycleInterior m σ)) x) = (1, 3) := by
      intro x hx
      rcases Finset.mem_image.mp (show x ∈ hiSet from hx) with ⟨i, _, rfl⟩
      rw [addBoundsRel_outDeg_int, addBoundsRel_inDeg_int,
        cycleInterior_outDeg σ hσ, cycleInterior_inDeg σ hσ]
      have hnot : ¬ (hiV m i).val < 2 * m := by dsimp [hiV]; omega
      simp [hnot]
    rw [Multiset.map_congr rfl hconst, Multiset.map_const']
    have hcard : hiSet.card = 2 * m := by
      dsimp only [hiSet]
      rw [Finset.card_image_of_injective _ (fun _ _ h => hiV_inj (embInt4_inj h)),
        Finset.card_univ, Fintype.card_fin]
    change Multiset.replicate hiSet.card (1, 3) = Multiset.replicate (2 * m) (1, 3)
    rw [hcard]
  rw [hbt_map, hlo_map, hhi_map]

/-! ## Section 4: Canonical Directed Keys, Component Induction, and All-`m` `SameDeck` -/

/-- Canonical lexicographic minimum directed adjacency matrix over all permutations of a
vertex list `l`. -/
def deckKey {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (l : List (Fin n)) :
    List (List Bool) :=
  (l.permutations.toFinset.image (cardMatrix r)).min'
    ⟨cardMatrix r l, Finset.mem_image.mpr ⟨l, by simp [List.mem_permutations], rfl⟩⟩

private theorem key_attained {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    ∃ l', l'.Perm l ∧ cardMatrix r l' = deckKey r l := by
  have hmem : deckKey r l ∈ l.permutations.toFinset.image (cardMatrix r) :=
    Finset.min'_mem _ _
  rcases Finset.mem_image.mp hmem with ⟨l', hl', heq⟩
  exact ⟨l', List.mem_permutations.mp (List.mem_toFinset.mp hl'), heq⟩

/-- Matching canonical key multiplicities on `eventCards n k` implies full directed
`SameDeck r s k`. -/
theorem sameDeck_of_counts {n k : ℕ} (r s : Fin n → Fin n → Prop)
    [DecidableRel r] [DecidableRel s]
    (h : ∀ K, ((eventCards n k).map (deckKey r)).count K =
              ((eventCards n k).map (deckKey s)).count K) :
    SameDeck r s k := by
  choose f hf ef using key_attained r
  choose g hg eg using key_attained s
  refine ⟨f, g, hf, hg, ?_⟩
  simpa only [ef, eg] using (List.perm_iff_count.mpr h)

private theorem deckKey_perm {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l₁ l₂ : List (Fin n)} (hp : l₁.Perm l₂) :
    deckKey r l₁ = deckKey r l₂ := by
  have hset : l₁.permutations.toFinset.image (cardMatrix r) =
      l₂.permutations.toFinset.image (cardMatrix r) := by
    ext M
    simp only [Finset.mem_image, List.mem_toFinset, List.mem_permutations]
    exact ⟨fun ⟨p, h1, hM⟩ => ⟨p, h1.trans hp, hM⟩,
           fun ⟨p, h2, hM⟩ => ⟨p, h2.trans hp.symm, hM⟩⟩
  unfold deckKey
  congr 1

/-- Canonical directed isomorphism key of a finite event subset `s`. -/
def cardKey {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (s : Finset (Fin n)) :
    List (List Bool) :=
  deckKey r (s.sort (· ≤ ·))

/-- Number of `k`-element subsets of `Fin n` with canonical directed key `K`. -/
def keyCount {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (k : ℕ) (K : List (List Bool)) : ℕ :=
  (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => cardKey r s = K)).card

private theorem pairwise_lt_sublist {α : Type*} [LinearOrder α] :
    ∀ {L l : List α}, L.Pairwise (· < ·) → l.Pairwise (· < ·) → (∀ x ∈ l, x ∈ L) → List.Sublist l L
  | [], [], _, _, _ => List.Sublist.slnil
  | [], b :: bs, _, _, hsub => by
    exfalso
    exact List.not_mem_nil (hsub b (by simp))
  | a :: as, [], _, _, _ => List.nil_sublist _
  | a :: as, b :: bs, hL, hl, hsub => by
    have hL' := List.pairwise_cons.mp hL
    have hl' := List.pairwise_cons.mp hl
    have hb : b ∈ a :: as := hsub b (by simp)
    rcases List.mem_cons.mp hb with hba | hbas
    · subst hba
      refine List.Sublist.cons_cons b (pairwise_lt_sublist hL'.2 hl'.2 ?_)
      intro x hx
      have hxb : b < x := hl'.1 x hx
      rcases List.mem_cons.mp (hsub x (List.mem_cons_of_mem b hx)) with rfl | hxas
      · exact False.elim (lt_irrefl x hxb)
      · exact hxas
    · refine List.Sublist.cons a (pairwise_lt_sublist hL'.2 hl ?_)
      intro x hx
      have hab : a < b := hL'.1 b hbas
      rcases List.mem_cons.mp (hsub x hx) with hxa | hxas
      · subst hxa
        rcases List.mem_cons.mp hx with rfl | hxbs
        · exact False.elim (lt_irrefl x hab)
        · exact False.elim (lt_asymm hab (hl'.1 x hxbs))
      · exact hxas

private theorem mem_eventCards_iff {n k : ℕ} (l : List (Fin n)) :
    l ∈ eventCards n k ↔ l.Pairwise (· < ·) ∧ l.length = k := by
  unfold eventCards
  rw [List.mem_sublistsLen]
  constructor
  · rintro ⟨hsub, hlen⟩
    exact ⟨(List.pairwise_lt_finRange n).sublist hsub, hlen⟩
  · rintro ⟨hpw, hlen⟩
    exact ⟨pairwise_lt_sublist (List.pairwise_lt_finRange n) hpw (fun x _ => List.mem_finRange x), hlen⟩

private theorem sort_mem_eventCards {n k : ℕ} (s : Finset (Fin n)) (hs : s.card = k) :
    s.sort (· ≤ ·) ∈ eventCards n k := by
  rw [mem_eventCards_iff]
  refine ⟨?_, by rw [Finset.length_sort, hs]⟩
  have hle : (s.sort (· ≤ ·)).Pairwise (· ≤ ·) := s.pairwise_sort (· ≤ ·)
  have hnd : (s.sort (· ≤ ·)).Pairwise (· ≠ ·) := s.sort_nodup (· ≤ ·)
  exact (hle.and hnd).imp (fun h => lt_of_le_of_ne h.1 h.2)

private theorem eventCards_nodup (n k : ℕ) : (eventCards n k).Nodup :=
  List.nodup_sublistsLen k (List.nodup_finRange n)

private theorem eventCards_eq_sort_toFinset {n k : ℕ} {l : List (Fin n)}
    (hl : l ∈ eventCards n k) :
    l.toFinset.sort (· ≤ ·) = l := by
  have hpw : l.Pairwise (· < ·) := ((mem_eventCards_iff l).mp hl).1
  have hnd : l.Nodup := hpw.imp ne_of_lt
  have hperm : (l.toFinset.sort (· ≤ ·)).Perm l := by
    rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _) hnd]
    intro x
    simp [Finset.mem_sort]
  exact hperm.eq_of_pairwise (fun _ _ _ _ h1 h2 => le_antisymm h1 h2)
    (Finset.pairwise_sort _ _) (hpw.imp le_of_lt)

private theorem eventCards_countP_eq_powersetCard {n k : ℕ} (P : Finset (Fin n) → Bool) :
    (eventCards n k).countP (fun l => P l.toFinset) =
      (((Finset.univ : Finset (Fin n)).powersetCard k).filter (fun s => P s = true)).card := by
  have hnd := eventCards_nodup n k
  have hfilter_nd : ((eventCards n k).filter (fun l => P l.toFinset)).Nodup := hnd.filter _
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup hfilter_nd]
  refine Finset.card_bij (fun l _ => l.toFinset) ?_ ?_ ?_
  · intro l hl
    rw [List.mem_toFinset, List.mem_filter] at hl
    have hpw := ((mem_eventCards_iff l).mp hl.1).1
    have hlen := ((mem_eventCards_iff l).mp hl.1).2
    have hnd_l : l.Nodup := hpw.imp ne_of_lt
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨by rw [List.toFinset_card_of_nodup hnd_l, hlen], hl.2⟩
  · intro l₁ hl₁ l₂ hl₂ heq
    rw [List.mem_toFinset, List.mem_filter] at hl₁ hl₂
    rw [← eventCards_eq_sort_toFinset hl₁.1, ← eventCards_eq_sort_toFinset hl₂.1, heq]
  · intro s hs
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hs
    refine ⟨s.sort (· ≤ ·), ?_, by ext x; simp⟩
    rw [List.mem_toFinset, List.mem_filter]
    have hto : (s.sort (· ≤ ·)).toFinset = s := by ext x; simp
    exact ⟨sort_mem_eventCards s hs.1, by rw [hto]; exact hs.2⟩

private theorem eventCards_map_deckKey_count {n k : ℕ}
    (r : Fin n → Fin n → Prop) [DecidableRel r] (K : List (List Bool)) :
    ((eventCards n k).map (deckKey r)).count K = keyCount r k K := by
  rw [List.count_eq_countP, List.countP_map]
  have hcongr : (eventCards n k).countP ((fun x => x == K) ∘ deckKey r) =
      (eventCards n k).countP (fun l => decide (cardKey r l.toFinset = K)) := by
    apply List.countP_congr
    intro l hl
    simp only [Function.comp_apply]
    rw [cardKey, eventCards_eq_sort_toFinset hl]
    simp
  rw [hcongr, eventCards_countP_eq_powersetCard (fun s => decide (cardKey r s = K))]
  simp [keyCount]

/-- Matching `keyCount` across all canonical keys at size `k` implies `SameDeck r s k`. -/
theorem sameDeck_of_keyCounts {n k : ℕ} (r s : Fin n → Fin n → Prop)
    [DecidableRel r] [DecidableRel s]
    (h : ∀ K, keyCount r k K = keyCount s k K) :
    SameDeck r s k := by
  apply sameDeck_of_counts
  intro K
  rw [eventCards_map_deckKey_count, eventCards_map_deckKey_count]
  exact h K

private def matAllFalse (M : List (List Bool)) : Bool :=
  M.all fun row => row.all fun b => !b

private def matEdgeCount (M : List (List Bool)) : ℕ :=
  M.foldl (fun acc row => acc + row.countP id) 0

private def matHasRowGe2 (M : List (List Bool)) : Bool :=
  M.any fun row => 2 ≤ row.countP id

private def matColTrueCount (M : List (List Bool)) (j : ℕ) : ℕ :=
  M.countP fun row => row[j]?.getD false

private def matHasColGe2 (M : List (List Bool)) : Bool :=
  (List.range M.length).any fun j => 2 ≤ matColTrueCount M j

private def matIsSubposet3 (t : Subposet3) (M : List (List Bool)) : Bool :=
  match t with
  | .antichain3 => decide (matEdgeCount M = 0)
  | .chain2Plus1 => decide (matEdgeCount M = 1)
  | .vee => decide (matEdgeCount M = 2) && matHasRowGe2 M
  | .wedge => decide (matEdgeCount M = 2) && matHasColGe2 M
  | .chain3 => decide (matEdgeCount M = 3)

private theorem matEdgeCount_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    matEdgeCount (cardMatrix r l) =
      (l.map fun a => l.countP fun b => decide (r a b)).sum := by
  have hfold : ∀ (rows : List (List Bool)) (init : ℕ),
      rows.foldl (fun acc row => acc + row.countP id) init =
        init + (rows.map fun row => row.countP id).sum := by
    intro rows
    induction rows with
    | nil => intro init; simp
    | cons hd tl ih =>
      intro init
      simp only [List.foldl_cons, ih, List.map_cons, List.sum_cons]
      omega
  unfold matEdgeCount cardMatrix
  rw [hfold, zero_add, List.map_map]
  congr 1
  apply List.map_congr_left
  intro a _
  simp [List.countP_map]

private theorem matEdgeCount_perm {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l l' : List (Fin n)} (hp : l.Perm l') :
    matEdgeCount (cardMatrix r l) = matEdgeCount (cardMatrix r l') := by
  rw [matEdgeCount_cardMatrix, matEdgeCount_cardMatrix]
  have h1 : (l.map fun a => l.countP fun b => decide (r a b)) =
      (l.map fun a => l'.countP fun b => decide (r a b)) := by
    apply List.map_congr_left
    intro a _
    exact hp.countP_eq _
  rw [h1]
  exact (hp.map _).sum_eq

private theorem matHasRowGe2_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    matHasRowGe2 (cardMatrix r l) = true ↔ ∃ a ∈ l, 2 ≤ l.countP (fun b => decide (r a b)) := by
  simp [matHasRowGe2, cardMatrix, List.countP_map, Function.comp_def]

private theorem matColTrueCount_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) (j : ℕ) (hj : j < l.length) :
    matColTrueCount (cardMatrix r l) j = l.countP (fun a => decide (r a (l[j]'hj))) := by
  unfold matColTrueCount cardMatrix
  rw [List.countP_map]
  apply List.countP_congr
  intro a _
  simp [hj]

private theorem matHasColGe2_cardMatrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    matHasColGe2 (cardMatrix r l) = true ↔ ∃ b ∈ l, 2 ≤ l.countP (fun a => decide (r a b)) := by
  unfold matHasColGe2
  simp only [List.any_eq_true, List.mem_range, decide_eq_true_eq]
  have hlen : (cardMatrix r l).length = l.length := by simp [cardMatrix]
  rw [hlen]
  constructor
  · rintro ⟨j, hj, hge⟩
    rw [matColTrueCount_cardMatrix r l j hj] at hge
    exact ⟨l[j]'hj, List.getElem_mem hj, hge⟩
  · rintro ⟨b, hb, hge⟩
    rcases List.getElem_of_mem hb with ⟨j, hj, rfl⟩
    refine ⟨j, hj, ?_⟩
    rw [matColTrueCount_cardMatrix r l j hj]
    exact hge

private theorem matEdgeCount_eq_subsetEdgeCount {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    {l : List (Fin n)} (hnd : l.Nodup) :
    matEdgeCount (cardMatrix r l) = subsetEdgeCount r l.toFinset := by
  rw [matEdgeCount_cardMatrix]
  unfold subsetEdgeCount
  rw [Finset.card_filter, Finset.sum_product]
  rw [← List.sum_toFinset (f := fun a => l.countP fun b => decide (r a b)) hnd]
  apply Finset.sum_congr rfl
  intro a _
  rw [← Finset.card_filter, List.countP_eq_length_filter,
    ← List.toFinset_card_of_nodup (hnd.filter _)]
  congr 1
  ext b
  simp

private theorem countP_ge2_iff_exists_ne {α : Type*} [DecidableEq α] {l : List α} (hnd : l.Nodup)
    (p : α → Bool) :
    2 ≤ l.countP p ↔ ∃ x ∈ l, ∃ y ∈ l, x ≠ y ∧ p x = true ∧ p y = true := by
  rw [List.countP_eq_length_filter, ← List.toFinset_card_of_nodup (hnd.filter _),
    show (2 : ℕ) = 1 + 1 from rfl, Nat.succ_le_iff, Finset.one_lt_card_iff]
  simp only [List.mem_toFinset, List.mem_filter]
  constructor
  · rintro ⟨x, y, ⟨hx, hpx⟩, ⟨hy, hpy⟩, hne⟩
    exact ⟨x, hx, y, hy, hne, hpx, hpy⟩
  · rintro ⟨x, hx, y, hy, hne, hpx, hpy⟩
    exact ⟨x, y, ⟨hx, hpx⟩, ⟨hy, hpy⟩, hne⟩

/-- Directed `k`-deck equality preserves `antichainHistogram` at `k`, and directed `3`-deck
equality preserves every three-event induced subposet count `subposet3Count`. -/
theorem sameDeck_preserves_subposet3_and_antichain_counts {n : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s] :
    (∀ k, SameDeck r s k → antichainHistogram r k = antichainHistogram s k) ∧
    (SameDeck r s 3 → ∀ t : Subposet3, subposet3Count r t = subposet3Count s t) := by
  constructor
  · intro k hdeck
    have hinv : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (l l' : List (Fin n)),
        l.Perm l' → matAllFalse (cardMatrix q l) = matAllFalse (cardMatrix q l') := by
      intro q _ l l' hp
      apply Bool.eq_iff_iff.mpr
      simp only [matAllFalse, cardMatrix, List.all_eq_true, List.mem_map, forall_exists_index,
        and_imp, forall_apply_eq_imp_iff₂, Bool.not_eq_true', decide_eq_false_iff_not]
      constructor <;> intro h a ha b hb
      · exact h a (hp.symm.subset ha) b (hp.symm.subset hb)
      · exact h a (hp.subset ha) b (hp.subset hb)
    have hcp := same_deck_preserves_induced_counts r s hdeck matAllFalse hinv
    have hbridge : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q],
        (eventCards n k).countP (fun l => matAllFalse (cardMatrix q l)) =
          antichainHistogram q k := by
      intro q _
      have hcongr : (eventCards n k).countP (fun l => matAllFalse (cardMatrix q l)) =
          (eventCards n k).countP (fun l =>
            decide (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain q l.toFinset)) := by
        apply List.countP_congr
        intro l _
        simp [matAllFalse, cardMatrix,
          DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain]
      rw [hcongr, eventCards_countP_eq_powersetCard (fun u =>
        decide (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain q u))]
      unfold antichainHistogram
      simp only [decide_eq_true_eq]
    rw [← hbridge r, ← hbridge s]
    exact hcp
  · intro hdeck t
    have hinv : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q] (l l' : List (Fin n)),
        l.Perm l' → matIsSubposet3 t (cardMatrix q l) = matIsSubposet3 t (cardMatrix q l') := by
      intro q _ l l' hp
      cases t <;> simp only [matIsSubposet3, matEdgeCount_perm q hp]
      · congr 1
        apply Bool.eq_iff_iff.mpr
        rw [matHasRowGe2_cardMatrix, matHasRowGe2_cardMatrix]
        constructor <;> rintro ⟨a, ha, hge⟩
        · exact ⟨a, hp.subset ha, by rwa [← hp.countP_eq]⟩
        · exact ⟨a, hp.symm.subset ha, by rwa [hp.countP_eq]⟩
      · congr 1
        apply Bool.eq_iff_iff.mpr
        rw [matHasColGe2_cardMatrix, matHasColGe2_cardMatrix]
        constructor <;> rintro ⟨b, hb, hge⟩
        · exact ⟨b, hp.subset hb, by rwa [← hp.countP_eq]⟩
        · exact ⟨b, hp.symm.subset hb, by rwa [hp.countP_eq]⟩
    have hcp := same_deck_preserves_induced_counts r s hdeck (matIsSubposet3 t) hinv
    have hbridge : ∀ (q : Fin n → Fin n → Prop) [DecidableRel q],
        (eventCards n 3).countP (fun l => matIsSubposet3 t (cardMatrix q l)) =
          subposet3Count q t := by
      intro q _
      have hcongr : (eventCards n 3).countP (fun l => matIsSubposet3 t (cardMatrix q l)) =
          (eventCards n 3).countP (fun l => decide (IsSubposet3Type q t l.toFinset)) := by
        apply List.countP_congr
        intro l hl
        have hnd : l.Nodup := (((mem_eventCards_iff l).mp hl).1).imp ne_of_lt
        cases t <;> simp only [matIsSubposet3, IsSubposet3Type, matEdgeCount_eq_subsetEdgeCount q hnd,
          decide_eq_true_eq, Bool.and_eq_true]
        · refine and_congr Iff.rfl ?_
          rw [matHasRowGe2_cardMatrix]
          constructor
          · rintro ⟨a, ha, hge⟩
            rcases (countP_ge2_iff_exists_ne hnd _).mp hge with ⟨b, hb, c, hc, hne, hab, hac⟩
            exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb,
              c, List.mem_toFinset.mpr hc, hne, of_decide_eq_true hab, of_decide_eq_true hac⟩
          · rintro ⟨a, ha, b, hb, c, hc, hne, hab, hac⟩
            refine ⟨a, List.mem_toFinset.mp ha, (countP_ge2_iff_exists_ne hnd _).mpr ?_⟩
            exact ⟨b, List.mem_toFinset.mp hb, c, List.mem_toFinset.mp hc, hne,
              decide_eq_true hab, decide_eq_true hac⟩
        · refine and_congr Iff.rfl ?_
          rw [matHasColGe2_cardMatrix]
          constructor
          · rintro ⟨c, hc, hge⟩
            rcases (countP_ge2_iff_exists_ne hnd _).mp hge with ⟨a, ha, b, hb, hne, hac, hbc⟩
            exact ⟨a, List.mem_toFinset.mpr ha, b, List.mem_toFinset.mpr hb,
              c, List.mem_toFinset.mpr hc, hne, of_decide_eq_true hac, of_decide_eq_true hbc⟩
          · rintro ⟨a, ha, b, hb, c, hc, hne, hac, hbc⟩
            refine ⟨c, List.mem_toFinset.mp hc, (countP_ge2_iff_exists_ne hnd _).mpr ?_⟩
            exact ⟨a, List.mem_toFinset.mp ha, b, List.mem_toFinset.mp hb, hne,
              decide_eq_true hac, decide_eq_true hbc⟩
      rw [hcongr, eventCards_countP_eq_powersetCard (fun u => decide (IsSubposet3Type q t u))]
      unfold subposet3Count
      simp only [decide_eq_true_eq]
    rw [← hbridge r, ← hbridge s]
    exact hcp

/-! ### Relational isomorphism invariance of `cardKey` and `matRel` -/

private theorem cardKey_eq_of_relIso {n₁ n₂ : ℕ}
    {r₁ : Fin n₁ → Fin n₁ → Prop} {r₂ : Fin n₂ → Fin n₂ → Prop}
    [DecidableRel r₁] [DecidableRel r₂]
    {s₁ : Finset (Fin n₁)} {s₂ : Finset (Fin n₂)}
    (e : (fun a b : s₁ => r₁ a.1 b.1) ≃r (fun a b : s₂ => r₂ a.1 b.1)) :
    cardKey r₁ s₁ = cardKey r₂ s₂ := by
  have himg_sub : ∀ {m₁ m₂ : ℕ} {q₁ : Fin m₁ → Fin m₁ → Prop} {q₂ : Fin m₂ → Fin m₂ → Prop}
      [DecidableRel q₁] [DecidableRel q₂] {u₁ : Finset (Fin m₁)} {u₂ : Finset (Fin m₂)}
      (f : (fun a b : u₁ => q₁ a.1 b.1) ≃r (fun a b : u₂ => q₂ a.1 b.1)),
      (u₁.sort (· ≤ ·)).permutations.toFinset.image (cardMatrix q₁) ⊆
        (u₂.sort (· ≤ ·)).permutations.toFinset.image (cardMatrix q₂) := by
    intro m₁ m₂ q₁ q₂ _ _ u₁ u₂ f M hM
    rcases Finset.mem_image.mp hM with ⟨p₁, hp₁, rfl⟩
    have hperm₁ : p₁.Perm (u₁.sort (· ≤ ·)) := List.mem_permutations.mp (List.mem_toFinset.mp hp₁)
    have hp₁_mem : ∀ x ∈ p₁, x ∈ u₁ := fun x hx =>
      (Finset.mem_sort (· ≤ ·)).mp (hperm₁.subset hx)
    let p₂ : List (Fin m₂) := p₁.attach.map (fun ⟨x, hx⟩ => (f ⟨x, hp₁_mem x hx⟩).1)
    have hp₂_nd : p₂.Nodup := by
      have hnd₁ : p₁.Nodup := hperm₁.nodup_iff.mpr (u₁.sort_nodup (· ≤ ·))
      rw [List.nodup_map_iff_inj_on (List.nodup_attach.mpr hnd₁)]
      rintro ⟨a, ha⟩ _ ⟨b, hb⟩ _ hab
      have heq : (⟨a, hp₁_mem a ha⟩ : u₁) = ⟨b, hp₁_mem b hb⟩ := f.injective (Subtype.ext hab)
      exact Subtype.ext (congrArg (fun z : u₁ => z.1) heq)
    have hperm₂ : p₂.Perm (u₂.sort (· ≤ ·)) := by
      rw [List.perm_ext_iff_of_nodup hp₂_nd (u₂.sort_nodup (· ≤ ·))]
      intro y
      rw [Finset.mem_sort]
      constructor
      · intro hy
        rcases List.mem_map.mp hy with ⟨⟨x, hx⟩, _, rfl⟩
        exact (f ⟨x, hp₁_mem x hx⟩).2
      · intro hy
        let x := (f.symm ⟨y, hy⟩).1
        have hx : x ∈ p₁ := hperm₁.symm.subset ((Finset.mem_sort (· ≤ ·)).mpr (f.symm ⟨y, hy⟩).2)
        refine List.mem_map.mpr ⟨⟨x, hx⟩, List.mem_attach _ _, ?_⟩
        change (f (f.symm ⟨y, hy⟩)).1 = y
        simp
    have hmat : cardMatrix q₂ p₂ = cardMatrix q₁ p₁ := by
      unfold cardMatrix
      dsimp only [p₂]
      rw [List.map_map]
      have hinner : ∀ a : {x // x ∈ p₁},
          (p₁.attach.map fun b => decide (q₂ (f ⟨a.1, hp₁_mem a.1 a.2⟩).1
            (f ⟨b.1, hp₁_mem b.1 b.2⟩).1)) =
          p₁.map (fun b => decide (q₁ a.1 b)) := by
        intro a
        have hstep : (p₁.attach.map fun b => decide (q₂ (f ⟨a.1, hp₁_mem a.1 a.2⟩).1
            (f ⟨b.1, hp₁_mem b.1 b.2⟩).1)) =
            (p₁.attach.map fun b => decide (q₁ a.1 b.1)) := by
          apply List.map_congr_left
          intro b _
          have hiff : q₂ (f ⟨a.1, hp₁_mem a.1 a.2⟩).1 (f ⟨b.1, hp₁_mem b.1 b.2⟩).1 ↔ q₁ a.1 b.1 :=
            f.map_rel_iff (a := ⟨a.1, hp₁_mem a.1 a.2⟩) (b := ⟨b.1, hp₁_mem b.1 b.2⟩)
          exact decide_eq_decide.mpr hiff
        rw [hstep]
        exact List.attach_map_val (f := fun b => decide (q₁ a.1 b))
      have houter : (p₁.attach.map (fun a => (p₁.attach.map fun b =>
            decide (q₂ (f ⟨a.1, hp₁_mem a.1 a.2⟩).1 (f ⟨b.1, hp₁_mem b.1 b.2⟩).1)))) =
          (p₁.attach.map fun a => p₁.map fun b => decide (q₁ a.1 b)) := by
        apply List.map_congr_left
        intro a _
        exact hinner a
      calc
        List.map ((fun i => List.map (fun j => decide (q₂ i j))
            (List.map (fun x : {x // x ∈ p₁} => (f ⟨x.1, hp₁_mem x.1 x.2⟩).1) p₁.attach)) ∘
            fun x : {x // x ∈ p₁} => (f ⟨x.1, hp₁_mem x.1 x.2⟩).1) p₁.attach
            = List.map (fun a : {x // x ∈ p₁} => List.map (fun b : {x // x ∈ p₁} =>
                decide (q₂ (f ⟨a.1, hp₁_mem a.1 a.2⟩).1 (f ⟨b.1, hp₁_mem b.1 b.2⟩).1))
                p₁.attach) p₁.attach := by
              apply List.map_congr_left
              intro a _
              simp [List.map_map, Function.comp_def]
        _ = p₁.attach.map (fun a => p₁.map fun b => decide (q₁ a.1 b)) := houter
        _ = p₁.map (fun a => p₁.map fun b => decide (q₁ a b)) :=
              List.attach_map_val (f := fun a => p₁.map fun b => decide (q₁ a b))
    exact Finset.mem_image.mpr ⟨p₂, List.mem_toFinset.mpr (List.mem_permutations.mpr hperm₂), hmat⟩
  have hset_eq : (s₁.sort (· ≤ ·)).permutations.toFinset.image (cardMatrix r₁) =
      (s₂.sort (· ≤ ·)).permutations.toFinset.image (cardMatrix r₂) :=
    Finset.Subset.antisymm (himg_sub e) (himg_sub e.symm)
  unfold cardKey deckKey
  congr 1

/-- Directed relation on `Fin K.length` decoded from a Boolean adjacency matrix `K`. -/
def matRel (K : List (List Bool)) (i j : Fin K.length) : Prop :=
  ((K.get i)[j.val]?.getD false) = true

instance matRel_decidable (K : List (List Bool)) : DecidableRel (matRel K) := by
  intro i j
  unfold matRel
  infer_instance

private theorem cardKey_length {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (s : Finset (Fin n)) :
    (cardKey r s).length = s.card := by
  rcases key_attained r (s.sort (· ≤ ·)) with ⟨l', hperm, hmat⟩
  change (deckKey r (s.sort (· ≤ ·))).length = s.card
  rw [← hmat, cardMatrix, List.length_map, hperm.length_eq, Finset.length_sort]

private theorem cardKey_relIso_matRel {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (s : Finset (Fin n)) :
    Nonempty ((matRel (cardKey r s)) ≃r (fun a b : s => r a.1 b.1)) := by
  rcases key_attained r (s.sort (· ≤ ·)) with ⟨l', hperm, hmat⟩
  have hlen : (cardKey r s).length = l'.length := by
    rw [cardKey_length, ← Finset.length_sort (s := s) (r := (· ≤ ·)), hperm.length_eq]
  have hnd : l'.Nodup := hperm.nodup_iff.mpr (s.sort_nodup (· ≤ ·))
  have hmem_iff : ∀ x, x ∈ l' ↔ x ∈ s := fun x => by
    rw [hperm.mem_iff, Finset.mem_sort]
  let toFun : Fin (cardKey r s).length → s := fun i =>
    ⟨l'[i.val]'(by omega), (hmem_iff _).mp (List.getElem_mem _)⟩
  have hinj : Function.Injective toFun := by
    intro i j hij
    have hv : l'[i.val]'(by omega) = l'[j.val]'(by omega) := congrArg Subtype.val hij
    have hidx := (List.Nodup.getElem_inj_iff hnd).mp hv
    exact Fin.ext hidx
  have hsurj : Function.Surjective toFun := by
    rintro ⟨x, hx⟩
    rcases List.getElem_of_mem ((hmem_iff x).mpr hx) with ⟨idx, hidx, rfl⟩
    exact ⟨⟨idx, by omega⟩, rfl⟩
  let eqv : Fin (cardKey r s).length ≃ s := Equiv.ofBijective toFun ⟨hinj, hsurj⟩
  refine ⟨⟨eqv, @fun i j => ?_⟩⟩
  change r (toFun i).1 (toFun j).1 ↔ matRel (cardKey r s) i j
  unfold matRel
  have hget : (cardKey r s).get i = l'.map (fun y => decide (r (l'[i.val]'(by omega)) y)) := by
    have hmlen : (cardMatrix r l').length = l'.length := by simp [cardMatrix]
    have h1 : (cardKey r s)[i.val] = (cardMatrix r l')[i.val]'(by omega) := by
      simp [cardKey, hmat]
    change (cardKey r s)[i.val] = _
    rw [h1]
    simp [cardMatrix]
  rw [hget, List.getElem?_map, List.getElem?_eq_getElem (by omega)]
  simp [toFun]

private theorem cardKey_matRel_univ {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (s : Finset (Fin n)) :
    cardKey (matRel (cardKey r s)) Finset.univ = cardKey r s := by
  obtain ⟨e⟩ := cardKey_relIso_matRel r s
  let uIso : (fun a b : (Finset.univ : Finset (Fin (cardKey r s).length)) =>
      matRel (cardKey r s) a.1 b.1) ≃r (fun a b : s => r a.1 b.1) :=
    { toEquiv :=
        { toFun := fun a => e a.1
          invFun := fun b => ⟨e.symm b, Finset.mem_univ _⟩
          left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
          right_inv := fun b => e.apply_symm_apply b }
      map_rel_iff' := @fun a b => e.map_rel_iff }
  exact cardKey_eq_of_relIso uIso

private theorem relIso_of_cardKey_eq {n₁ n₂ : ℕ}
    {r₁ : Fin n₁ → Fin n₁ → Prop} {r₂ : Fin n₂ → Fin n₂ → Prop}
    [DecidableRel r₁] [DecidableRel r₂]
    {s₁ : Finset (Fin n₁)} {s₂ : Finset (Fin n₂)}
    (h : cardKey r₁ s₁ = cardKey r₂ s₂) :
    Nonempty ((fun a b : s₁ => r₁ a.1 b.1) ≃r (fun a b : s₂ => r₂ a.1 b.1)) := by
  obtain ⟨e₁⟩ := cardKey_relIso_matRel r₁ s₁
  obtain ⟨e₂⟩ := cardKey_relIso_matRel r₂ s₂
  rw [h] at e₁
  exact ⟨e₁.symm.trans e₂⟩

/-! ### Undirected component count and general pair-union induction -/

private def undirEdge {α : Type*} (r : α → α → Prop) (a b : α) : Prop :=
  r a b ∨ r b a

private noncomputable def numComp {α : Type*} [Fintype α] (r : α → α → Prop) : ℕ :=
  Nat.card (Quot (undirEdge r))

private theorem numComp_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} (e : r ≃r s) :
    numComp r = numComp s := by
  let fwd : Quot (undirEdge r) → Quot (undirEdge s) :=
    Quot.lift (fun a => Quot.mk _ (e a)) (fun a b hab => by
      apply Quot.sound
      rcases hab with h | h
      · exact Or.inl (e.map_rel_iff.mpr h)
      · exact Or.inr (e.map_rel_iff.mpr h))
  let bwd : Quot (undirEdge s) → Quot (undirEdge r) :=
    Quot.lift (fun b => Quot.mk _ (e.symm b)) (fun a b hab => by
      apply Quot.sound
      rcases hab with h | h
      · exact Or.inl (e.symm.map_rel_iff.mpr h)
      · exact Or.inr (e.symm.map_rel_iff.mpr h))
  have hl : Function.LeftInverse bwd fwd := by
    intro q; refine Quot.inductionOn q fun a => ?_; simp [fwd, bwd]
  have hr : Function.RightInverse bwd fwd := by
    intro q; refine Quot.inductionOn q fun b => ?_; simp [fwd, bwd]
  exact Nat.card_congr ⟨fwd, bwd, hl, hr⟩

private theorem numComp_pos_of_nonempty {α : Type*} [Fintype α] [Nonempty α]
    (r : α → α → Prop) : 0 < numComp r := by
  have : Finite (Quot (undirEdge r)) := Finite.of_surjective _ Quot.mk_surjective
  have : Nonempty (Quot (undirEdge r)) := ⟨Quot.mk _ (Classical.arbitrary α)⟩
  exact Nat.card_pos

private theorem numComp_ge_two_iff {α : Type*} [Fintype α] (r : α → α → Prop) :
    2 ≤ numComp r ↔ ∃ a b : α, Quot.mk (undirEdge r) a ≠ Quot.mk (undirEdge r) b := by
  have : Finite (Quot (undirEdge r)) := Finite.of_surjective _ Quot.mk_surjective
  classical
  have : Fintype (Quot (undirEdge r)) := Fintype.ofFinite _
  unfold numComp
  rw [Nat.card_eq_fintype_card, show (2 : ℕ) = 1 + 1 from rfl, Nat.succ_le_iff,
    Fintype.one_lt_card_iff]
  constructor
  · rintro ⟨q₁, q₂, hne⟩
    obtain ⟨a, rfl⟩ := Quot.exists_rep q₁
    obtain ⟨b, rfl⟩ := Quot.exists_rep q₂
    exact ⟨a, b, hne⟩
  · rintro ⟨a, b, hne⟩
    exact ⟨Quot.mk _ a, Quot.mk _ b, hne⟩

private theorem numComp_lt_of_merged_edge {α₁ α₂ : Type*} [Fintype α₁] [Fintype α₂]
    {r₁ : α₁ → α₁ → Prop} {r₂ : α₂ → α₂ → Prop}
    (e : α₁ ≃ α₂)
    (hmono : ∀ a b, undirEdge r₁ a b → undirEdge r₂ (e a) (e b))
    {u v : α₁} (hne : Quot.mk (undirEdge r₁) u ≠ Quot.mk (undirEdge r₁) v)
    (heq : Quot.mk (undirEdge r₂) (e u) = Quot.mk (undirEdge r₂) (e v)) :
    numComp r₂ < numComp r₁ := by
  classical
  have : Finite (Quot (undirEdge r₁)) := Finite.of_surjective _ Quot.mk_surjective
  have : Finite (Quot (undirEdge r₂)) := Finite.of_surjective _ Quot.mk_surjective
  have : Fintype (Quot (undirEdge r₁)) := Fintype.ofFinite _
  have : Fintype (Quot (undirEdge r₂)) := Fintype.ofFinite _
  let q : Quot (undirEdge r₁) → Quot (undirEdge r₂) :=
    Quot.lift (fun a => Quot.mk _ (e a)) (fun a b hab => Quot.sound (hmono a b hab))
  have himg : ((Finset.univ : Finset (Quot (undirEdge r₁))).erase (Quot.mk _ u)).image q =
      Finset.univ := by
    ext y
    simp only [Finset.mem_image, Finset.mem_erase, Finset.mem_univ, and_true, iff_true]
    obtain ⟨b, rfl⟩ := Quot.exists_rep y
    by_cases hbu : Quot.mk (undirEdge r₁) (e.symm b) = Quot.mk (undirEdge r₁) u
    · refine ⟨Quot.mk _ v, hne.symm, ?_⟩
      change Quot.mk _ (e v) = Quot.mk _ b
      have hq : q (Quot.mk _ (e.symm b)) = q (Quot.mk _ u) := congrArg q hbu
      simp only [q, Equiv.apply_symm_apply] at hq
      exact heq.symm.trans hq.symm
    · refine ⟨Quot.mk _ (e.symm b), hbu, ?_⟩
      simp [q]
  unfold numComp
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
  calc
    Fintype.card (Quot (undirEdge r₂)) = (Finset.univ : Finset (Quot (undirEdge r₂))).card := rfl
    _ = (((Finset.univ : Finset (Quot (undirEdge r₁))).erase (Quot.mk _ u)).image q).card := by
      rw [himg]
    _ ≤ ((Finset.univ : Finset (Quot (undirEdge r₁))).erase (Quot.mk _ u)).card :=
      Finset.card_image_le
    _ < (Finset.univ : Finset (Quot (undirEdge r₁))).card :=
      Finset.card_erase_lt_of_mem (Finset.mem_univ _)

private def splitCount (K_U K_V T : List (List Bool)) : ℕ :=
  ((Finset.univ : Finset (Finset (Fin T.length) × Finset (Fin T.length))).filter
    (fun p => p.1 ∪ p.2 = Finset.univ ∧
      cardKey (matRel T) p.1 = K_U ∧ cardKey (matRel T) p.2 = K_V)).card

private theorem keyCount_eq_univ_filter_card {n : ℕ}
    (r : Fin n → Fin n → Prop) [DecidableRel r] (K : List (List Bool)) :
    keyCount r K.length K =
      ((Finset.univ : Finset (Finset (Fin n))).filter (fun s => cardKey r s = K)).card := by
  unfold keyCount
  congr 1
  ext s
  simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
    Finset.mem_univ]
  exact ⟨fun h => h.2, fun h => ⟨by rw [← cardKey_length r s, h], h⟩⟩

private theorem keyCount_mul_eq_sum_splitCount {n : ℕ}
    (r : Fin n → Fin n → Prop) [DecidableRel r]
    (K_U K_V : List (List Bool))
    (Keys : Finset (List (List Bool)))
    (hKeys : ∀ W : Finset (Fin n), cardKey r W ∈ Keys) :
    keyCount r K_U.length K_U * keyCount r K_V.length K_V =
      ∑ T ∈ Keys, splitCount K_U K_V T * keyCount r T.length T := by
  rw [keyCount_eq_univ_filter_card, keyCount_eq_univ_filter_card, ← Finset.card_product]
  let Pairs : Finset (Finset (Fin n) × Finset (Fin n)) :=
    (Finset.univ.filter (fun s => cardKey r s = K_U)) ×ˢ
      (Finset.univ.filter (fun s => cardKey r s = K_V))
  have hpart : Pairs.card =
      ∑ W : Finset (Fin n), (Pairs.filter (fun p => p.1 ∪ p.2 = W)).card := by
    rw [← Finset.card_biUnion]
    · congr 1
      ext p
      simp only [Finset.mem_biUnion, Finset.mem_univ, Finset.mem_filter, true_and]
      exact ⟨fun hp => ⟨p.1 ∪ p.2, hp, rfl⟩, fun ⟨_, hp, _⟩ => hp⟩
    · intro W₁ _ W₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro p h1 h2
      exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
  have hfiber : ∀ W : Finset (Fin n),
      (Pairs.filter (fun p => p.1 ∪ p.2 = W)).card = splitCount K_U K_V (cardKey r W) := by
    intro W
    obtain ⟨e⟩ := cardKey_relIso_matRel r W
    let emb : Fin (cardKey r W).length → Fin n := fun i => (e i).1
    have hemb_inj : Function.Injective emb := fun i j hij => e.injective (Subtype.ext hij)
    have hkey_img : ∀ A : Finset (Fin (cardKey r W).length),
        cardKey (matRel (cardKey r W)) A = cardKey r (A.image emb) := by
      intro A
      let f : (fun a b : A => matRel (cardKey r W) a.1 b.1) ≃r
          (fun a b : A.image emb => r a.1 b.1) :=
        { toEquiv :=
            { toFun := fun a => ⟨emb a.1, Finset.mem_image_of_mem emb a.2⟩
              invFun := fun b =>
                let i := e.symm ⟨b.1, by
                  rcases Finset.mem_image.mp b.2 with ⟨a, _, hab⟩
                  rw [← hab]
                  exact (e a).2⟩
                ⟨i, by
                  rcases Finset.mem_image.mp b.2 with ⟨a, ha, hab⟩
                  have hia : i = a := e.injective (by
                    apply Subtype.ext
                    change (e (e.symm _)).1 = (e a).1
                    simp [emb, hab])
                  rwa [hia]⟩
              left_inv := fun a => by
                apply Subtype.ext
                exact e.symm_apply_apply a.1
              right_inv := fun b => by
                apply Subtype.ext
                change (e (e.symm _)).1 = b.1
                simp }
          map_rel_iff' := @fun a b => e.map_rel_iff }
      exact cardKey_eq_of_relIso f
    have himg_univ : (Finset.univ : Finset (Fin (cardKey r W).length)).image emb = W := by
      ext x
      simp only [Finset.mem_image, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨i, rfl⟩; exact (e i).2
      · intro hx; exact ⟨e.symm ⟨x, hx⟩, by simp [emb]⟩
    symm
    unfold splitCount
    refine Finset.card_bij (fun p _ => (p.1.image emb, p.2.image emb)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and]
      refine ⟨⟨by rw [← hkey_img, hp.2.1], by rw [← hkey_img, hp.2.2]⟩, ?_⟩
      rw [← Finset.image_union, hp.1, himg_univ]
    · intro p₁ _ p₂ _ h
      have h1 := Prod.mk.inj h
      exact Prod.ext (Finset.image_injective hemb_inj h1.1) (Finset.image_injective hemb_inj h1.2)
    · intro q hq
      simp only [Pairs, Finset.mem_filter, Finset.mem_product, Finset.mem_univ, true_and] at hq
      have hsub1 : q.1 ⊆ W := by rw [← hq.2]; exact Finset.subset_union_left
      have hsub2 : q.2 ⊆ W := by rw [← hq.2]; exact Finset.subset_union_right
      let A' : Finset (Fin (cardKey r W).length) := Finset.univ.filter (fun i => emb i ∈ q.1)
      let B' : Finset (Fin (cardKey r W).length) := Finset.univ.filter (fun i => emb i ∈ q.2)
      have hA_img : A'.image emb = q.1 := by
        ext x
        simp only [A', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx =>
          ⟨e.symm ⟨x, hsub1 hx⟩, by simpa [emb] using hx, by simp [emb]⟩⟩
      have hB_img : B'.image emb = q.2 := by
        ext x
        simp only [B', Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
        exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx =>
          ⟨e.symm ⟨x, hsub2 hx⟩, by simpa [emb] using hx, by simp [emb]⟩⟩
      refine ⟨(A', B'), ?_, Prod.ext hA_img hB_img⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      refine ⟨?_, by rw [hkey_img, hA_img, hq.1.1], by rw [hkey_img, hB_img, hq.1.2]⟩
      ext i
      simp only [A', B', Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
      have hmemW : emb i ∈ q.1 ∪ q.2 := by rw [hq.2]; exact (e i).2
      exact Finset.mem_union.mp hmemW
  change Pairs.card = _
  rw [hpart]
  simp_rw [hfiber]
  rw [← Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := Keys) (g := cardKey r)
    (fun W _ => hKeys W)]
  apply Finset.sum_congr rfl
  intro T _
  have hconst : ∑ W ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun W => cardKey r W = T),
      splitCount K_U K_V (cardKey r W) =
      ∑ _W ∈ (Finset.univ : Finset (Finset (Fin n))).filter (fun W => cardKey r W = T),
        splitCount K_U K_V T := by
    apply Finset.sum_congr rfl
    intro W hW
    rw [(Finset.mem_filter.mp hW).2]
  rw [hconst, Finset.sum_const, smul_eq_mul, keyCount_eq_univ_filter_card, mul_comm]

/-- General Kelly-Ulam component induction for finite directed graphs: if `r₁` and `r₂`
agree on all connected induced `k`-card counts for `1 <= k < B`, then they agree on every
(connected or disconnected) induced `k`-card count for all `k < B`. -/
theorem keyCount_eq_of_connected_eq {n₁ n₂ : ℕ}
    (r₁ : Fin n₁ → Fin n₁ → Prop) (r₂ : Fin n₂ → Fin n₂ → Prop)
    [DecidableRel r₁] [DecidableRel r₂]
    (B : ℕ)
    (hconn : ∀ k, 1 ≤ k → k < B → ∀ K : List (List Bool),
      K.length = k → numComp (matRel K) = 1 →
      keyCount r₁ k K = keyCount r₂ k K) :
    ∀ k < B, ∀ K : List (List Bool), keyCount r₁ k K = keyCount r₂ k K := by
  intro k
  induction k using Nat.strongRecOn with
  | ind k ih_k =>
    intro hkB K
    have hcomp_ind : ∀ c : ℕ, ∀ M : List (List Bool),
        numComp (matRel M) = c → keyCount r₁ k M = keyCount r₂ k M := by
      intro c
      induction c using Nat.strongRecOn with
      | ind c ih_c =>
        intro M hMcomp
        by_cases hlen : M.length = k
        · by_cases hboth0 : keyCount r₁ k M = 0 ∧ keyCount r₂ k M = 0
          · exact hboth0.1.trans hboth0.2.symm
          · have hatt : cardKey (matRel M) Finset.univ = M := by
              by_cases h1 : keyCount r₁ k M ≠ 0
              · obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
                have hks : cardKey r₁ s = M := (Finset.mem_filter.mp hs).2
                rw [← hks]; exact cardKey_matRel_univ r₁ s
              · push Not at h1
                have h2 : keyCount r₂ k M ≠ 0 := fun h2 => hboth0 ⟨h1, h2⟩
                obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2)
                have hks : cardKey r₂ s = M := (Finset.mem_filter.mp hs).2
                rw [← hks]; exact cardKey_matRel_univ r₂ s
            cases k with
            | zero =>
              have h0 : ∀ {m : ℕ} (q : Fin m → Fin m → Prop) [DecidableRel q],
                  keyCount q 0 M = if ([] : List (List Bool)) = M then 1 else 0 := by
                intro m q _
                unfold keyCount
                rw [Finset.powersetCard_zero]
                have hnil : cardKey q ∅ = [] := by
                  have := cardKey_length q (∅ : Finset (Fin m))
                  simp only [Finset.card_empty, List.length_eq_zero_iff] at this
                  exact this
                split_ifs with hM
                · rw [Finset.filter_singleton,
                    ite_eq_left_iff.mpr (fun hc => absurd (hnil.trans hM) hc),
                    Finset.card_singleton]
                · rw [Finset.filter_singleton,
                    ite_eq_right_iff.mpr (fun hc => absurd (hnil.symm.trans hc) hM),
                    Finset.card_empty]
              rw [h0 r₁, h0 r₂]
            | succ k' =>
              have hne : Nonempty (Fin M.length) := ⟨⟨0, by omega⟩⟩
              have hcpos : 0 < c := hMcomp ▸ numComp_pos_of_nonempty (matRel M)
              by_cases hc1 : c = 1
              · exact hconn (k' + 1) (by omega) hkB M hlen (hMcomp.trans hc1)
              · have hc2 : 2 ≤ c := by omega
                obtain ⟨u₀, v₀, huv⟩ := (numComp_ge_two_iff (matRel M)).mp (hMcomp.symm ▸ hc2)
                classical
                let U_set : Finset (Fin M.length) :=
                  Finset.univ.filter fun x =>
                    Quot.mk (undirEdge (matRel M)) x = Quot.mk (undirEdge (matRel M)) u₀
                let V_set : Finset (Fin M.length) := Finset.univ \ U_set
                have hu0 : u₀ ∈ U_set := by simp [U_set]
                have hv0 : v₀ ∈ V_set := by simp [V_set, U_set, huv.symm]
                have hUV_disj : Disjoint U_set V_set := disjoint_sdiff_self_right
                have hUV_union : U_set ∪ V_set = Finset.univ := Finset.union_sdiff_of_subset (Finset.subset_univ _)
                have hUV_sum : U_set.card + V_set.card = M.length := by
                  rw [← Finset.card_union_of_disjoint hUV_disj, hUV_union, Finset.card_univ, Fintype.card_fin]
                have hU_pos : 0 < U_set.card := Finset.card_pos.mpr ⟨u₀, hu0⟩
                have hV_pos : 0 < V_set.card := Finset.card_pos.mpr ⟨v₀, hv0⟩
                have hU_lt : U_set.card < k' + 1 := by omega
                have hV_lt : V_set.card < k' + 1 := by omega
                have hno_cross_M : ∀ x ∈ U_set, ∀ y ∈ V_set, ¬ undirEdge (matRel M) x y := by
                  intro x hx y hy hxy
                  have hqx : Quot.mk (undirEdge (matRel M)) x = Quot.mk (undirEdge (matRel M)) u₀ :=
                    (Finset.mem_filter.mp hx).2
                  have hqy : Quot.mk (undirEdge (matRel M)) y = Quot.mk (undirEdge (matRel M)) u₀ :=
                    (Quot.sound hxy).symm.trans hqx
                  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqy⟩)
                have hquot_ne_M : ∀ x ∈ U_set, ∀ y ∈ V_set,
                    Quot.mk (undirEdge (matRel M)) x ≠ Quot.mk (undirEdge (matRel M)) y := by
                  intro x hx y hy hxy
                  have hqx := (Finset.mem_filter.mp hx).2
                  have hqy : Quot.mk (undirEdge (matRel M)) y = Quot.mk (undirEdge (matRel M)) u₀ :=
                    hxy.symm.trans hqx
                  exact (Finset.mem_sdiff.mp hy).2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hqy⟩)
                let K_U := cardKey (matRel M) U_set
                let K_V := cardKey (matRel M) V_set
                have hKU_len : K_U.length = U_set.card := cardKey_length _ _
                have hKV_len : K_V.length = V_set.card := cardKey_length _ _
                let Keys : Finset (List (List Bool)) :=
                  (Finset.univ : Finset (Finset (Fin n₁))).image (cardKey r₁) ∪
                  (Finset.univ : Finset (Finset (Fin n₂))).image (cardKey r₂)
                have hKeys1 : ∀ W : Finset (Fin n₁), cardKey r₁ W ∈ Keys := fun W =>
                  Finset.mem_union_left _ (Finset.mem_image_of_mem _ (Finset.mem_univ W))
                have hKeys2 : ∀ W : Finset (Fin n₂), cardKey r₂ W ∈ Keys := fun W =>
                  Finset.mem_union_right _ (Finset.mem_image_of_mem _ (Finset.mem_univ W))
                have hM_mem : M ∈ Keys := by
                  by_cases h1 : keyCount r₁ (k' + 1) M ≠ 0
                  · obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h1)
                    rw [← (Finset.mem_filter.mp hs).2]; exact hKeys1 s
                  · push Not at h1
                    have h2 : keyCount r₂ (k' + 1) M ≠ 0 := fun h2 => hboth0 ⟨h1, h2⟩
                    obtain ⟨s, hs⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero h2)
                    rw [← (Finset.mem_filter.mp hs).2]; exact hKeys2 s
                have heq1 := keyCount_mul_eq_sum_splitCount r₁ K_U K_V Keys hKeys1
                have heq2 := keyCount_mul_eq_sum_splitCount r₂ K_U K_V Keys hKeys2
                have hlhs : keyCount r₁ K_U.length K_U * keyCount r₁ K_V.length K_V =
                    keyCount r₂ K_U.length K_U * keyCount r₂ K_V.length K_V := by
                  rw [ih_k K_U.length (by omega) (by omega) K_U,
                      ih_k K_V.length (by omega) (by omega) K_V]
                have hsum_eq : ∑ T ∈ Keys, splitCount K_U K_V T * keyCount r₁ T.length T =
                    ∑ T ∈ Keys, splitCount K_U K_V T * keyCount r₂ T.length T :=
                  heq1.symm.trans (hlhs.trans heq2)
                rw [← Finset.add_sum_erase _ _ hM_mem, ← Finset.add_sum_erase _ _ hM_mem] at hsum_eq
                have hrest_eq : ∑ T ∈ Keys.erase M, splitCount K_U K_V T * keyCount r₁ T.length T =
                    ∑ T ∈ Keys.erase M, splitCount K_U K_V T * keyCount r₂ T.length T := by
                  apply Finset.sum_congr rfl
                  intro T hT
                  by_cases hsp : splitCount K_U K_V T = 0
                  · simp [hsp]
                  · obtain ⟨⟨A, B_set⟩, hAB⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hsp)
                    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hAB
                    rcases hAB with ⟨hAB_union, hA_key, hB_key⟩
                    have hA_card : A.card = U_set.card := by
                      rw [← cardKey_length (matRel T) A, hA_key, hKU_len]
                    have hB_card : B_set.card = V_set.card := by
                      rw [← cardKey_length (matRel T) B_set, hB_key, hKV_len]
                    have hT_le : T.length ≤ k' + 1 := by
                      have := Finset.card_union_le A B_set
                      rw [hAB_union, Finset.card_univ, Fintype.card_fin] at this
                      omega
                    by_cases hT_lt : T.length < k' + 1
                    · rw [ih_k T.length hT_lt (by omega) T]
                    · have hT_eq : T.length = k' + 1 := by omega
                      have hAB_disj : Disjoint A B_set := by
                        rw [Finset.disjoint_iff_inter_eq_empty, ← Finset.card_eq_zero]
                        have hci := Finset.card_union_add_card_inter A B_set
                        rw [hAB_union, Finset.card_univ, Fintype.card_fin] at hci
                        omega
                      obtain ⟨eU⟩ := relIso_of_cardKey_eq (hA_key.symm : K_U = cardKey (matRel T) A)
                      obtain ⟨eV⟩ := relIso_of_cardKey_eq (hB_key.symm : K_V = cardKey (matRel T) B_set)
                      let fwd : Fin M.length → Fin T.length := fun x =>
                        if hx : x ∈ U_set then (eU ⟨x, hx⟩).1
                        else (eV ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1
                      let bwd : Fin T.length → Fin M.length := fun y =>
                        if hy : y ∈ A then (eU.symm ⟨y, hy⟩).1
                        else (eV.symm ⟨y, by
                          have hmem : y ∈ A ∪ B_set := by rw [hAB_union]; exact Finset.mem_univ y
                          exact (Finset.mem_union.mp hmem).resolve_left hy⟩).1
                      have hleft : Function.LeftInverse bwd fwd := by
                        intro x
                        dsimp only [fwd, bwd]
                        by_cases hx : x ∈ U_set
                        · simp only [hx, ↓reduceDIte, (eU ⟨x, hx⟩).2]
                          exact congrArg Subtype.val (eU.symm_apply_apply ⟨x, hx⟩)
                        · have hnotA : (eV ⟨x, Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩⟩).1 ∉ A :=
                            Finset.disjoint_right.mp hAB_disj (eV _).2
                          simp only [hx, ↓reduceDIte, hnotA]
                          exact congrArg Subtype.val (eV.symm_apply_apply _)
                      have hright : Function.RightInverse bwd fwd := by
                        intro y
                        dsimp only [fwd, bwd]
                        by_cases hy : y ∈ A
                        · simp only [hy, ↓reduceDIte, (eU.symm ⟨y, hy⟩).2]
                          exact congrArg Subtype.val (eU.apply_symm_apply ⟨y, hy⟩)
                        · have hyB : y ∈ B_set := (Finset.mem_union.mp (by rw [hAB_union]; exact Finset.mem_univ y)).resolve_left hy
                          have hnotU : (eV.symm ⟨y, hyB⟩).1 ∉ U_set :=
                            (Finset.mem_sdiff.mp (eV.symm ⟨y, hyB⟩).2).2
                          simp only [hy, ↓reduceDIte, hnotU]
                          exact congrArg Subtype.val (eV.apply_symm_apply ⟨y, hyB⟩)
                      let eAll : Fin M.length ≃ Fin T.length := ⟨fwd, bwd, hleft, hright⟩
                      have hmono : ∀ a b, undirEdge (matRel M) a b →
                          undirEdge (matRel T) (eAll a) (eAll b) := by
                        intro a b hab
                        by_cases ha : a ∈ U_set <;> by_cases hb : b ∈ U_set
                        · simp only [eAll, Equiv.coe_fn_mk, fwd, ha, hb, ↓reduceDIte]
                          rcases hab with h | h
                          · exact Or.inl (eU.map_rel_iff.mpr h)
                          · exact Or.inr (eU.map_rel_iff.mpr h)
                        · exfalso
                          exact hno_cross_M a ha b (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hb⟩) hab
                        · exfalso
                          have hba : undirEdge (matRel M) b a := hab.symm
                          exact hno_cross_M b hb a (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, ha⟩) hba
                        · simp only [eAll, Equiv.coe_fn_mk, fwd, ha, hb, ↓reduceDIte]
                          rcases hab with h | h
                          · exact Or.inl (eV.map_rel_iff.mpr h)
                          · exact Or.inr (eV.map_rel_iff.mpr h)
                      by_cases hcross : ∃ a ∈ A, ∃ b ∈ B_set, undirEdge (matRel T) a b
                      · rcases hcross with ⟨a, ha, b, hb, hab⟩
                        let u := eAll.symm a
                        let v := eAll.symm b
                        have huU : u ∈ U_set := by
                          change bwd a ∈ U_set
                          simp only [bwd, ha, ↓reduceDIte]
                          exact (eU.symm ⟨a, ha⟩).2
                        have hvV : v ∈ V_set := by
                          change bwd b ∈ V_set
                          have hbnotA : b ∉ A := Finset.disjoint_right.mp hAB_disj hb
                          simp only [bwd, hbnotA, ↓reduceDIte]
                          exact (eV.symm ⟨b, hb⟩).2
                        have hlt_comp : numComp (matRel T) < c := by
                          rw [← hMcomp]
                          exact numComp_lt_of_merged_edge eAll hmono
                            (hquot_ne_M u huU v hvV)
                            (by simp only [u, v, Equiv.apply_symm_apply]; exact Quot.sound hab)
                        rw [hT_eq, ih_c (numComp (matRel T)) hlt_comp T rfl]
                      · exfalso
                        have hT_att : cardKey (matRel T) Finset.univ = T := by
                          have hTm : T ∈ Keys := Finset.mem_of_mem_erase hT
                          rcases Finset.mem_union.mp hTm with h1 | h2
                          · rcases Finset.mem_image.mp h1 with ⟨s, _, rfl⟩
                            exact cardKey_matRel_univ r₁ s
                          · rcases Finset.mem_image.mp h2 with ⟨s, _, rfl⟩
                            exact cardKey_matRel_univ r₂ s
                        have hiso : (fun a b : (Finset.univ : Finset (Fin M.length)) =>
                            matRel M a.1 b.1) ≃r
                            (fun a b : (Finset.univ : Finset (Fin T.length)) =>
                            matRel T a.1 b.1) :=
                          { toEquiv :=
                              { toFun := fun x => ⟨eAll x.1, Finset.mem_univ _⟩
                                invFun := fun y => ⟨eAll.symm y.1, Finset.mem_univ _⟩
                                left_inv := fun x => Subtype.ext (eAll.symm_apply_apply x.1)
                                right_inv := fun y => Subtype.ext (eAll.apply_symm_apply y.1) }
                            map_rel_iff' := @fun x y => by
                              change matRel T (eAll x.1) (eAll y.1) ↔ matRel M x.1 y.1
                              by_cases hx : x.1 ∈ U_set <;> by_cases hy : y.1 ∈ U_set
                              · simp only [eAll, Equiv.coe_fn_mk, fwd, hx, hy, ↓reduceDIte]
                                exact eU.map_rel_iff
                              · constructor
                                · intro hxy
                                  exfalso
                                  apply hcross
                                  refine ⟨eAll x.1, ?_, eAll y.1, ?_, Or.inl hxy⟩
                                  · simp only [eAll, Equiv.coe_fn_mk, fwd, hx, ↓reduceDIte]; exact (eU _).2
                                  · simp only [eAll, Equiv.coe_fn_mk, fwd, hy, ↓reduceDIte]; exact (eV _).2
                                · intro hxy
                                  exfalso
                                  exact hno_cross_M x.1 hx y.1
                                    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hy⟩) (Or.inl hxy)
                              · constructor
                                · intro hxy
                                  exfalso
                                  apply hcross
                                  refine ⟨eAll y.1, ?_, eAll x.1, ?_, Or.inr hxy⟩
                                  · simp only [eAll, Equiv.coe_fn_mk, fwd, hy, ↓reduceDIte]; exact (eU _).2
                                  · simp only [eAll, Equiv.coe_fn_mk, fwd, hx, ↓reduceDIte]; exact (eV _).2
                                · intro hxy
                                  exfalso
                                  exact hno_cross_M y.1 hy x.1
                                    (Finset.mem_sdiff.mpr ⟨Finset.mem_univ _, hx⟩) (Or.inr hxy)
                              · simp only [eAll, Equiv.coe_fn_mk, fwd, hx, hy, ↓reduceDIte]
                                exact eV.map_rel_iff }
                        have hMT : M = T := by
                          rw [← hatt, ← hT_att]
                          exact cardKey_eq_of_relIso hiso
                        exact (Finset.mem_erase.mp hT).1 hMT.symm
                rw [hrest_eq] at hsum_eq
                have hmul_eq : splitCount K_U K_V M * keyCount r₁ M.length M =
                    splitCount K_U K_V M * keyCount r₂ M.length M :=
                  Nat.add_right_cancel hsum_eq
                have hsp_pos : 0 < splitCount K_U K_V M := by
                  unfold splitCount
                  refine Finset.card_pos.mpr ⟨(U_set, V_set), ?_⟩
                  simp [hUV_union, K_U, K_V]
                rw [hlen] at hmul_eq
                exact Nat.eq_of_mul_eq_mul_left hsp_pos hmul_eq
        · have hzero : ∀ {m : ℕ} (q : Fin m → Fin m → Prop) [DecidableRel q], keyCount q k M = 0 := by
            intro m q _
            unfold keyCount
            apply Finset.card_eq_zero.mpr
            apply Finset.filter_eq_empty_iff.mpr
            intro s hs hks
            have hsc := (Finset.mem_powersetCard.mp hs).2
            have hkl := cardKey_length q s
            rw [hks, hsc] at hkl
            exact hlen hkl
          rw [hzero r₁, hzero r₂]
    exact hcomp_ind (numComp (matRel K)) K rfl

/-! ### Alternating-cycle canonical models, connected arc counts, and bound-adjoining lift -/

private def altCycleRel (L : ℕ) (a b : Fin (2 * L)) : Prop :=
  a.val % 2 = 1 ∧ ((a.val + 1) % (2 * L) = b.val ∨ (b.val + 1) % (2 * L) = a.val)

private instance altCycleRel_decidable (L : ℕ) : DecidableRel (altCycleRel L) := by
  intro a b; unfold altCycleRel; infer_instance

private def altCycleDisjRel (m : ℕ) (a b : Fin (4 * m)) : Prop :=
  (∃ (ha : a.val < 2 * m) (hb : b.val < 2 * m),
    altCycleRel m ⟨a.val, ha⟩ ⟨b.val, hb⟩) ∨
  (∃ (ha : 2 * m ≤ a.val) (hb : 2 * m ≤ b.val),
    altCycleRel m ⟨a.val - 2 * m, by omega⟩ ⟨b.val - 2 * m, by omega⟩)

private instance altCycleDisjRel_decidable (m : ℕ) : DecidableRel (altCycleDisjRel m) := by
  intro a b; unfold altCycleDisjRel; infer_instance

private theorem altCycleRel_iff_mod {L : ℕ} (r s : Fin L) :
    altCycleRel L ⟨2 * r.val + 1, by omega⟩ ⟨2 * s.val, by omega⟩ ↔
      s.val = r.val ∨ s.val = (r.val + 1) % L := by
  unfold altCycleRel
  have hodd : (2 * r.val + 1) % 2 = 1 := by omega
  simp only [hodd, true_and]
  have hr := r.isLt
  have hs := s.isLt
  have hback : (2 * s.val + 1) % (2 * L) = 2 * r.val + 1 ↔ s.val = r.val := by
    rw [Nat.mod_eq_of_lt (by omega)]
    omega
  have hfwd : (2 * r.val + 1 + 1) % (2 * L) = 2 * s.val ↔ s.val = (r.val + 1) % L := by
    by_cases hlast : r.val + 1 < L
    · rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt hlast]
      omega
    · have hreq : r.val + 1 = L := by omega
      have h2eq : 2 * r.val + 1 + 1 = 2 * L := by omega
      rw [h2eq, hreq, Nat.mod_self, Nat.mod_self]
      omega
  rw [hfwd, hback, or_comm]

private theorem cycleSingle_iso_altCycle (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (cycleInterior m (finRotate (2 * m)) ≃r altCycleRel (2 * m)) := by
  let fwd : Fin (4 * m) → Fin (2 * (2 * m)) := fun x =>
    if hx : x.val < 2 * m then ⟨2 * x.val + 1, by omega⟩
    else ⟨2 * (x.val - 2 * m), by omega⟩
  let bwd : Fin (2 * (2 * m)) → Fin (4 * m) := fun t =>
    if t.val % 2 = 1 then ⟨t.val / 2, by omega⟩
    else ⟨2 * m + t.val / 2, by omega⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    dsimp only [fwd, bwd]
    by_cases hx : x.val < 2 * m
    · simp only [hx, ↓reduceDIte]
      split_ifs <;> (apply Fin.ext; dsimp; omega)
    · simp only [hx, ↓reduceDIte]
      split_ifs <;> (apply Fin.ext; dsimp; omega)
  have hright : Function.RightInverse bwd fwd := by
    intro t
    dsimp only [fwd, bwd]
    by_cases ht : t.val % 2 = 1
    · simp only [ht, ↓reduceIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
    · simp only [ht, ↓reduceIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
  refine ⟨⟨⟨fwd, bwd, hleft, hright⟩, @fun a b => ?_⟩⟩
  change altCycleRel (2 * m) (fwd a) (fwd b) ↔ cycleInterior m (finRotate (2 * m)) a b
  by_cases ha : a.val < 2 * m <;> by_cases hb : 2 * m ≤ b.val
  · have hnb : ¬ b.val < 2 * m := by omega
    simp only [fwd, ha, hnb, ↓reduceDIte]
    have h1 := altCycleRel_iff_mod (L := 2 * m) ⟨a.val, ha⟩ ⟨b.val - 2 * m, by omega⟩
    rw [h1]
    unfold cycleInterior
    simp only [ha, hb, exists_true_left, Fin.ext_iff, finRotate_val (by omega : 2 ≤ 2 * m)]
  · have hblt : b.val < 2 * m := by omega
    simp only [fwd, ha, hblt, ↓reduceDIte]
    constructor
    · rintro ⟨_, h1 | h2⟩
      · have hmod := Nat.mod_mod_of_dvd (2 * a.val + 1 + 1) (dvd_mul_right 2 (2 * m))
        dsimp at h1; omega
      · have hmod := Nat.mod_mod_of_dvd (2 * b.val + 1 + 1) (dvd_mul_right 2 (2 * m))
        dsimp at h2; omega
    · rintro ⟨_, hb', _⟩; omega
  · simp only [fwd, ha, show ¬ b.val < 2 * m by omega, ↓reduceDIte]
    constructor
    · rintro ⟨hodd, _⟩; dsimp at hodd; omega
    · rintro ⟨ha', _, _⟩; omega
  · have hblt : b.val < 2 * m := by omega
    simp only [fwd, ha, hblt, ↓reduceDIte]
    constructor
    · rintro ⟨hodd, _⟩; dsimp at hodd; omega
    · rintro ⟨ha', _, _⟩; omega

private theorem cycleSplit_iso_altCycleDisj (m : ℕ) (hm : 2 ≤ m) :
    Nonempty (cycleInterior m (doubledRotation m) ≃r altCycleDisjRel m) := by
  let fwd : Fin (4 * m) → Fin (4 * m) := fun x =>
    if hx1 : x.val < m then ⟨2 * x.val + 1, by omega⟩
    else if hx2 : x.val < 2 * m then ⟨2 * m + 2 * (x.val - m) + 1, by omega⟩
    else if hx3 : x.val < 3 * m then ⟨2 * (x.val - 2 * m), by omega⟩
    else ⟨2 * m + 2 * (x.val - 3 * m), by omega⟩
  let bwd : Fin (4 * m) → Fin (4 * m) := fun t =>
    if ht : t.val < 2 * m then
      if t.val % 2 = 1 then ⟨t.val / 2, by omega⟩
      else ⟨2 * m + t.val / 2, by omega⟩
    else
      if t.val % 2 = 1 then ⟨m + (t.val - 2 * m) / 2, by omega⟩
      else ⟨3 * m + (t.val - 2 * m) / 2, by omega⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    dsimp only [fwd, bwd]
    by_cases hx1 : x.val < m
    · simp only [hx1, ↓reduceDIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
    · by_cases hx2 : x.val < 2 * m
      · simp only [hx1, hx2, ↓reduceDIte]
        split_ifs <;> (apply Fin.ext; dsimp at *; omega)
      · by_cases hx3 : x.val < 3 * m
        · simp only [hx1, hx2, hx3, ↓reduceDIte]
          split_ifs <;> (apply Fin.ext; dsimp at *; omega)
        · simp only [hx1, hx2, hx3, ↓reduceDIte]
          split_ifs <;> (apply Fin.ext; dsimp at *; omega)
  have hright : Function.RightInverse bwd fwd := by
    intro t
    dsimp only [fwd, bwd]
    by_cases ht : t.val < 2 * m <;> by_cases hp : t.val % 2 = 1
    · simp only [ht, hp, ↓reduceDIte, ↓reduceIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
    · simp only [ht, hp, ↓reduceDIte, ↓reduceIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
    · simp only [ht, hp, ↓reduceDIte, ↓reduceIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
    · simp only [ht, hp, ↓reduceDIte, ↓reduceIte]
      split_ifs <;> (apply Fin.ext; dsimp at *; omega)
  refine ⟨⟨⟨fwd, bwd, hleft, hright⟩, @fun a b => ?_⟩⟩
  change altCycleDisjRel m (fwd a) (fwd b) ↔ cycleInterior m (doubledRotation m) a b
  by_cases ha1 : a.val < m
  · by_cases hb1 : b.val < 2 * m
    · constructor
      · rintro (⟨hfa, hfb, hrel⟩ | ⟨hfa, _, _⟩)
        · dsimp only [fwd] at hfa hfb hrel
          simp only [ha1, ↓reduceDIte] at hfa hfb hrel
          by_cases hb0 : b.val < m
          · simp only [hb0, ↓reduceDIte] at hrel
            rcases hrel with ⟨_, h1 | h2⟩
            · have := Nat.mod_mod_of_dvd (2 * a.val + 1 + 1) (dvd_mul_right 2 m)
              dsimp at h1; omega
            · have := Nat.mod_mod_of_dvd (2 * b.val + 1 + 1) (dvd_mul_right 2 m)
              dsimp at h2; omega
          · simp only [hb0, hb1, ↓reduceDIte] at hfb; omega
        · dsimp only [fwd] at hfa; simp only [ha1, ↓reduceDIte] at hfa; omega
      · rintro ⟨_, hb', _⟩; omega
    · by_cases hb3 : b.val < 3 * m
      · have hnbm : ¬ b.val < m := by omega
        simp only [fwd, ha1, hnbm, hb1, hb3, ↓reduceDIte]
        unfold altCycleDisjRel cycleInterior
        constructor
        · rintro (⟨_, _, hrel⟩ | ⟨hfa, _, _⟩)
          · have h1 := (altCycleRel_iff_mod ⟨a.val, ha1⟩ ⟨b.val - 2 * m, by omega⟩).mp hrel
            refine ⟨by omega, by omega, ?_⟩
            dsimp only
            rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm]
            simpa [ha1] using h1
          · dsimp at hfa; omega
        · rintro ⟨_, _, h⟩
          left
          refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
          rw [altCycleRel_iff_mod ⟨a.val, ha1⟩ ⟨b.val - 2 * m, by omega⟩]
          dsimp only at h
          rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
          simpa [ha1] using h
      · have hnbm : ¬ b.val < m := by omega
        simp only [fwd, ha1, hnbm, hb1, hb3, ↓reduceDIte]
        unfold altCycleDisjRel cycleInterior
        constructor
        · rintro (⟨_, hfb, _⟩ | ⟨hfa, _, _⟩)
          · change 2 * m + 2 * (b.val - 3 * m) < 2 * m at hfb; omega
          · change 2 * m ≤ 2 * a.val + 1 at hfa; omega
        · rintro ⟨_, _, h⟩
          dsimp only at h
          rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
          simp only [ha1, ↓reduceIte] at h
          have : (a.val + 1) % m < m := Nat.mod_lt _ (by omega)
          omega
  · by_cases ha2 : a.val < 2 * m
    · by_cases hb1 : b.val < 2 * m
      · constructor
        · rintro (⟨hfa, _, _⟩ | ⟨_, hfb, hrel⟩)
          · dsimp only [fwd] at hfa; simp only [ha1, ha2, ↓reduceDIte] at hfa; omega
          · dsimp only [fwd] at hfb hrel
            simp only [ha1, ha2, ↓reduceDIte] at hrel
            by_cases hb0 : b.val < m
            · simp only [hb0, ↓reduceDIte] at hfb; omega
            · simp only [hb0, hb1, ↓reduceDIte] at hrel
              rcases hrel with ⟨_, h1 | h2⟩
              · have := Nat.mod_mod_of_dvd (2 * (a.val - m) + 1 + 1) (dvd_mul_right 2 m)
                have heq : 2 * m + 2 * (a.val - m) + 1 - 2 * m = 2 * (a.val - m) + 1 := by omega
                dsimp at h1; simp only [heq] at h1; omega
              · have := Nat.mod_mod_of_dvd (2 * (b.val - m) + 1 + 1) (dvd_mul_right 2 m)
                have heq : 2 * m + 2 * (b.val - m) + 1 - 2 * m = 2 * (b.val - m) + 1 := by omega
                dsimp at h2; simp only [heq] at h2; omega
        · rintro ⟨_, hb', _⟩; omega
      · by_cases hb3 : b.val < 3 * m
        · have hnbm : ¬ b.val < m := by omega
          simp only [fwd, ha1, ha2, hnbm, hb1, hb3, ↓reduceDIte]
          unfold altCycleDisjRel cycleInterior
          constructor
          · rintro (⟨hfa, _, _⟩ | ⟨_, hfb, _⟩)
            · change 2 * m + 2 * (a.val - m) + 1 < 2 * m at hfa; omega
            · change 2 * m ≤ 2 * (b.val - 2 * m) at hfb; omega
          · rintro ⟨_, _, h⟩
            dsimp only at h
            rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
            simp only [ha1, ↓reduceIte] at h
            omega
        · have hnbm : ¬ b.val < m := by omega
          simp only [fwd, ha1, ha2, hnbm, hb1, hb3, ↓reduceDIte]
          unfold altCycleDisjRel cycleInterior
          constructor
          · rintro (⟨hfa, _, _⟩ | ⟨_, _, hrel⟩)
            · dsimp at hfa; omega
            · have hrel' : altCycleRel m ⟨2 * (a.val - m) + 1, by omega⟩
                  ⟨2 * (b.val - 3 * m), by omega⟩ := by
                convert hrel using 1 <;> (apply Fin.ext; dsimp; omega)
              have h1 := (altCycleRel_iff_mod ⟨a.val - m, by omega⟩
                ⟨b.val - 3 * m, by omega⟩).mp hrel'
              refine ⟨ha2, by omega, ?_⟩
              dsimp only
              rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm]
              simp only [ha1, ↓reduceIte]
              dsimp at h1
              omega
          · rintro ⟨_, _, h⟩
            right
            refine ⟨by dsimp; omega, by dsimp; omega, ?_⟩
            have h1 : b.val - 3 * m = a.val - m ∨ b.val - 3 * m = (a.val - m + 1) % m := by
              dsimp only at h
              rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
              simp only [ha1, ↓reduceIte] at h
              omega
            have hrel' := (altCycleRel_iff_mod ⟨a.val - m, by omega⟩
              ⟨b.val - 3 * m, by omega⟩).mpr h1
            convert hrel' using 1 <;> (apply Fin.ext; dsimp; omega)
    · constructor
      · rintro (⟨hfa, _, hrel⟩ | ⟨hfa, _, hrel⟩)
        · dsimp only [fwd] at hfa hrel
          by_cases ha3 : a.val < 3 * m
          · simp only [ha1, ha2, ha3, ↓reduceDIte] at hrel
            rcases hrel with ⟨hodd, _⟩; dsimp at hodd; omega
          · simp only [ha1, ha2, ha3, ↓reduceDIte] at hfa; omega
        · dsimp only [fwd] at hfa hrel
          by_cases ha3 : a.val < 3 * m
          · simp only [ha1, ha2, ha3, ↓reduceDIte] at hfa; omega
          · simp only [ha1, ha2, ha3, ↓reduceDIte] at hrel
            rcases hrel with ⟨hodd, _⟩; dsimp at hodd; omega
      · rintro ⟨ha', _, _⟩; omega

/-! ### Connected arc classification on `altCycleRel L` -/

private def cycleArc (L : ℕ) (hL : 1 ≤ L) (a : Fin (2 * L)) (k : ℕ) : Finset (Fin (2 * L)) :=
  (Finset.univ : Finset (Fin k)).image fun d => ⟨(a.val + d.val) % (2 * L), Nat.mod_lt _ (by omega)⟩

private theorem cycleArc_card {L : ℕ} (hL : 1 ≤ L) (a : Fin (2 * L)) {k : ℕ} (hk : k ≤ 2 * L) :
    (cycleArc L hL a k).card = k := by
  unfold cycleArc
  rw [Finset.card_image_of_injective, Finset.card_univ, Fintype.card_fin]
  intro d₁ d₂ h
  have hv := congrArg Fin.val h
  dsimp at hv
  have h1 := d₁.isLt
  have h2 := d₂.isLt
  have ha := a.isLt
  apply Fin.ext
  by_cases hlt1 : a.val + d₁.val < 2 * L <;> by_cases hlt2 : a.val + d₂.val < 2 * L
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
  · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
      Nat.mod_eq_of_lt (by omega)] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_of_lt hlt2] at hv; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
      Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private def predMod (L : ℕ) (hL : 1 ≤ L) (x : Fin (2 * L)) : Fin (2 * L) :=
  ⟨(x.val + 2 * L - 1) % (2 * L), Nat.mod_lt _ (by omega)⟩

private theorem predMod_notMem_cycleArc {L : ℕ} (hL : 1 ≤ L) (a : Fin (2 * L))
    {k : ℕ} (hk : k < 2 * L) :
    predMod L hL a ∉ cycleArc L hL a k := by
  intro hm
  rcases Finset.mem_image.mp hm with ⟨d, _, hd⟩
  have hv := congrArg Fin.val hd
  dsimp [predMod] at hv
  have ha := a.isLt
  have hdlt := d.isLt
  by_cases ha0 : a.val = 0
  · rw [ha0, zero_add, Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)] at hv
    omega
  · have hpred : (a.val + 2 * L - 1) % (2 * L) = a.val - 1 := by
      rw [show a.val + 2 * L - 1 = (a.val - 1) + 2 * L by omega, Nat.add_mod_right,
        Nat.mod_eq_of_lt (by omega)]
    rw [hpred] at hv
    by_cases hsum : a.val + d.val < 2 * L
    · rw [Nat.mod_eq_of_lt hsum] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega

private theorem cycleArc_inj {L : ℕ} (hL : 1 ≤ L) {k : ℕ} (hk1 : 1 ≤ k) (hk : k < 2 * L) :
    Function.Injective (fun a : Fin (2 * L) => cycleArc L hL a k) := by
  intro a b hab
  dsimp only at hab
  have ha_in : a ∈ cycleArc L hL b k := by
    rw [← hab]
    refine Finset.mem_image.mpr ⟨⟨0, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
    dsimp; exact Nat.mod_eq_of_lt a.isLt
  rcases Finset.mem_image.mp ha_in with ⟨d, _, hd⟩
  by_cases hd0 : d.val = 0
  · have hv := congrArg Fin.val hd
    dsimp at hv
    rw [hd0, add_zero, Nat.mod_eq_of_lt b.isLt] at hv
    exact Fin.ext hv.symm
  · exfalso
    have hprev_in : predMod L hL a ∈ cycleArc L hL b k := by
      refine Finset.mem_image.mpr ⟨⟨d.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
      have hv := congrArg Fin.val hd
      dsimp [predMod] at hv ⊢
      rw [← hv]
      have hb := b.isLt
      have hdlt := d.isLt
      by_cases hlt1 : b.val + d.val < 2 * L
      · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt (by omega)]
        rw [show b.val + d.val + 2 * L - 1 = (b.val + (d.val - 1)) + 2 * L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      · have hmod : (b.val + d.val) % (2 * L) = b.val + d.val - 2 * L := by
          rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        rw [hmod]
        by_cases hzero : b.val + d.val = 2 * L
        · rw [hzero, Nat.sub_self, zero_add, Nat.mod_eq_of_lt (by omega),
            show b.val + (d.val - 1) = 2 * L - 1 by omega, Nat.mod_eq_of_lt (by omega)]
        · rw [show b.val + d.val - 2 * L + 2 * L - 1 = b.val + (d.val - 1) by omega]
    rw [← hab] at hprev_in
    exact predMod_notMem_cycleArc hL a hk hprev_in

private theorem altCycleRel_undir_iff {L : ℕ} (a b : Fin (2 * L)) :
    undirEdge (altCycleRel L) a b ↔
      (a.val + 1) % (2 * L) = b.val ∨ (b.val + 1) % (2 * L) = a.val := by
  unfold undirEdge altCycleRel
  constructor
  · rintro (⟨_, h⟩ | ⟨_, h⟩)
    · exact h
    · exact h.symm
  · intro h
    by_cases ha : a.val % 2 = 1
    · exact Or.inl ⟨ha, h⟩
    · right
      refine ⟨?_, h.symm⟩
      rcases h with h1 | h2
      · have hmod := Nat.mod_mod_of_dvd (a.val + 1) (dvd_mul_right 2 L)
        rw [h1] at hmod; omega
      · have hmod := Nat.mod_mod_of_dvd (b.val + 1) (dvd_mul_right 2 L)
        rw [h2] at hmod; omega

private theorem mod_add_left_eq (x y M : ℕ) : (x % M + y) % M = (x + y) % M := by
  rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod]

private theorem mod_add_sub_mod_cancel {M : ℕ} (a y : ℕ) (ha : a < M) (hy : y < M) :
    (a + (y + M - a) % M) % M = y := by
  by_cases hay : a ≤ y
  · have h1 : (y + M - a) % M = y - a := by
      rw [show y + M - a = (y - a) + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
    rw [h1, show a + (y - a) = y by omega, Nat.mod_eq_of_lt hy]
  · have h1 : (y + M - a) % M = y + M - a := Nat.mod_eq_of_lt (by omega)
    rw [h1, show a + (y + M - a) = y + M by omega, Nat.add_mod_right, Nat.mod_eq_of_lt hy]

private theorem connected_subset_eq_cycleArc {L : ℕ} (hL : 2 ≤ L)
    (s : Finset (Fin (2 * L))) (hs1 : 1 ≤ s.card) (hslt : s.card < 2 * L)
    (hconn : numComp (fun a b : s => altCycleRel L a.1 b.1) = 1) :
    ∃ a : Fin (2 * L), s = cycleArc L (by omega) a s.card := by
  have hnot_all : ¬ ∀ x : Fin (2 * L), x ∈ s := by
    intro hall
    have heq : s = Finset.univ := Finset.eq_univ_iff_forall.mpr hall
    rw [heq, Finset.card_univ, Fintype.card_fin] at hslt
    omega
  have hex_start : ∃ a ∈ s, predMod L (by omega) a ∉ s := by
    by_contra hno
    push Not at hno
    obtain ⟨x₀, hx₀⟩ := Finset.card_pos.mp (by omega : 0 < s.card)
    have hstep : ∀ t ≤ 2 * L,
        ⟨(x₀.val + (2 * L - t)) % (2 * L), Nat.mod_lt _ (by omega)⟩ ∈ s := by
      intro t ht
      induction t with
      | zero =>
        simpa [Nat.add_mod_right, Nat.mod_eq_of_lt x₀.isLt] using hx₀
      | succ t ih =>
        have hp := hno _ (ih (by omega))
        convert hp using 1
        apply Fin.ext
        dsimp [predMod]
        have h1 : x₀.val + (2 * L - (t + 1)) + 2 * L =
            x₀.val + (2 * L - t) + (2 * L - 1) := by omega
        calc
          (x₀.val + (2 * L - (t + 1))) % (2 * L)
              = (x₀.val + (2 * L - (t + 1)) + 2 * L) % (2 * L) := (Nat.add_mod_right _ _).symm
          _ = (x₀.val + (2 * L - t) + (2 * L - 1)) % (2 * L) := by rw [h1]
          _ = ((x₀.val + (2 * L - t)) % (2 * L) + (2 * L - 1)) % (2 * L) :=
              (mod_add_left_eq _ _ _).symm
          _ = ((x₀.val + (2 * L - t)) % (2 * L) + 2 * L - 1) % (2 * L) := by
              congr 1; omega
    apply hnot_all
    intro y
    let d := (x₀.val + 2 * L - y.val) % (2 * L)
    have hd_lt : d < 2 * L := Nat.mod_lt _ (by omega)
    have ht := hstep d (by omega)
    convert ht using 1
    apply Fin.ext
    dsimp
    have hy := y.isLt; have hx := x₀.isLt
    by_cases hxy : y.val ≤ x₀.val
    · have hdeq : d = x₀.val - y.val := by
        dsimp [d]
        rw [show x₀.val + 2 * L - y.val = (x₀.val - y.val) + 2 * L by omega,
          Nat.add_mod_right, Nat.mod_eq_of_lt (by omega)]
      rw [hdeq, show x₀.val + (2 * L - (x₀.val - y.val)) = y.val + 2 * L by omega,
        Nat.add_mod_right, Nat.mod_eq_of_lt hy]
    · have hdeq : d = x₀.val + 2 * L - y.val := Nat.mod_eq_of_lt (by omega)
      rw [hdeq, show x₀.val + (2 * L - (x₀.val + 2 * L - y.val)) = y.val by omega,
        Nat.mod_eq_of_lt hy]
  obtain ⟨a, ha_in, ha_pred⟩ := hex_start
  let fwdMod : ℕ → Fin (2 * L) := fun d => ⟨(a.val + d) % (2 * L), Nat.mod_lt _ (by omega)⟩
  have hex_out : ∃ r, fwdMod r ∉ s := by
    by_contra hall
    push Not at hall
    apply hnot_all
    intro y
    have hy := hall ((y.val + 2 * L - a.val) % (2 * L))
    convert hy using 1
    exact Fin.ext (mod_add_sub_mod_cancel a.val y.val a.isLt y.isLt).symm
  classical
  let r := Nat.find hex_out
  have hr_out : fwdMod r ∉ s := Nat.find_spec hex_out
  have hr_in : ∀ d < r, fwdMod d ∈ s := fun d hd => by
    by_contra hnot
    exact Nat.find_min hex_out hd hnot
  have hr_pos : 0 < r := by
    by_contra h0
    have hr0 : r = 0 := by omega
    rw [hr0] at hr_out
    have : fwdMod 0 = a := Fin.ext (by dsimp [fwdMod]; exact Nat.mod_eq_of_lt a.isLt)
    exact hr_out (this ▸ ha_in)
  have hr_le : r ≤ 2 * L := by
    by_contra hgt
    apply hnot_all
    intro y
    have hd_lt : (y.val + 2 * L - a.val) % (2 * L) < r :=
      lt_trans (Nat.mod_lt _ (by omega)) (by omega)
    have hy := hr_in _ hd_lt
    convert hy using 1
    exact Fin.ext (mod_add_sub_mod_cancel a.val y.val a.isLt y.isLt).symm
  have hsub : cycleArc L (by omega) a r ⊆ s := by
    intro x hx
    rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
    exact hr_in d.val d.isLt
  have hr_lt : r < 2 * L := by
    have hcard := Finset.card_le_card hsub
    rw [cycleArc_card (by omega) a hr_le] at hcard
    omega
  have hs_eq : s = cycleArc L (by omega) a r := by
    apply Finset.Subset.antisymm _ hsub
    intro y hy
    by_contra hy_out
    have hno_cross : ∀ x₁ : s, ∀ x₂ : s,
        undirEdge (fun u v : s => altCycleRel L u.1 v.1) x₁ x₂ →
        (x₁.1 ∈ cycleArc L (by omega) a r ↔ x₂.1 ∈ cycleArc L (by omega) a r) := by
      have hone_way : ∀ x₁ : s, ∀ x₂ : s,
          undirEdge (fun u v : s => altCycleRel L u.1 v.1) x₁ x₂ →
          x₁.1 ∈ cycleArc L (by omega) a r → x₂.1 ∈ cycleArc L (by omega) a r := by
        intro x₁ x₂ hedge hx₁
        have hedge' := (altCycleRel_undir_iff x₁.1 x₂.1).mp hedge
        rcases Finset.mem_image.mp hx₁ with ⟨d, _, hdx₁⟩
        have hdx₁_val : (a.val + d.val) % (2 * L) = x₁.1.val := congrArg Fin.val hdx₁
        rcases hedge' with hfwd | hback
        · by_cases hd_last : d.val + 1 < r
          · refine Finset.mem_image.mpr ⟨⟨d.val + 1, hd_last⟩, Finset.mem_univ _, Fin.ext ?_⟩
            dsimp
            rw [← hfwd, ← hdx₁_val, mod_add_left_eq, add_assoc]
          · exfalso
            have hdr : d.val + 1 = r := by omega
            have hx2_eq : x₂.1 = fwdMod r := by
              apply Fin.ext
              dsimp [fwdMod]
              rw [← hfwd, ← hdx₁_val, mod_add_left_eq, add_assoc, hdr]
            exact hr_out (hx2_eq ▸ x₂.2)
        · by_cases hd0 : d.val = 0
          · exfalso
            have hx1_eq : x₁.1 = a := by
              apply Fin.ext
              rw [← hdx₁_val, hd0, add_zero, Nat.mod_eq_of_lt a.isLt]
            have hx2_eq : x₂.1 = predMod L (by omega) a := by
              apply Fin.ext
              dsimp [predMod]
              have ha := a.isLt; have hx2 := x₂.1.isLt
              rw [hx1_eq] at hback
              by_cases hlt : x₂.1.val + 1 < 2 * L
              · rw [Nat.mod_eq_of_lt hlt] at hback
                rw [show a.val + 2 * L - 1 = x₂.1.val + 2 * L by omega,
                  Nat.add_mod_right, Nat.mod_eq_of_lt hx2]
              · have hx2e : x₂.1.val + 1 = 2 * L := by omega
                rw [hx2e, Nat.mod_self] at hback
                rw [← hback, zero_add, Nat.mod_eq_of_lt (by omega)]
                omega
            exact ha_pred (hx2_eq ▸ x₂.2)
          · refine Finset.mem_image.mpr ⟨⟨d.val - 1, by omega⟩, Finset.mem_univ _, Fin.ext ?_⟩
            dsimp
            have hx2 := x₂.1.isLt; have ha := a.isLt; have hdlt := d.isLt
            have h1 : (a.val + (d.val - 1)) % (2 * L) = (x₁.1.val + 2 * L - 1) % (2 * L) := by
              rw [← hdx₁_val]
              have hstep_mod : (a.val + (d.val - 1) + 2 * L) = a.val + d.val + (2 * L - 1) := by omega
              calc
                (a.val + (d.val - 1)) % (2 * L)
                    = (a.val + (d.val - 1) + 2 * L) % (2 * L) := (Nat.add_mod_right _ _).symm
                _ = (a.val + d.val + (2 * L - 1)) % (2 * L) := by rw [hstep_mod]
                _ = ((a.val + d.val) % (2 * L) + (2 * L - 1)) % (2 * L) :=
                    (mod_add_left_eq _ _ _).symm
                _ = ((a.val + d.val) % (2 * L) + 2 * L - 1) % (2 * L) := by congr 1; omega
            rw [h1]
            by_cases hlt : x₂.1.val + 1 < 2 * L
            · rw [Nat.mod_eq_of_lt hlt] at hback
              rw [show x₁.1.val + 2 * L - 1 = x₂.1.val + 2 * L by omega,
                Nat.add_mod_right, Nat.mod_eq_of_lt hx2]
            · have hx2e : x₂.1.val + 1 = 2 * L := by omega
              rw [hx2e, Nat.mod_self] at hback
              rw [← hback, zero_add, Nat.mod_eq_of_lt (by omega)]
              omega
      exact fun x₁ x₂ h => ⟨hone_way x₁ x₂ h, hone_way x₂ x₁ h.symm⟩
    let ind : Quot (undirEdge (fun u v : s => altCycleRel L u.1 v.1)) → Bool :=
      Quot.lift (fun x => decide (x.1 ∈ cycleArc L (by omega) a r))
        (fun x₁ x₂ h => decide_eq_decide.mpr (hno_cross x₁ x₂ h))
    have hq_ne : Quot.mk (undirEdge (fun u v : s => altCycleRel L u.1 v.1)) ⟨a, ha_in⟩ ≠
        Quot.mk (undirEdge (fun u v : s => altCycleRel L u.1 v.1)) ⟨y, hy⟩ := by
      intro heq
      have hind := congrArg ind heq
      have ha_arc : a ∈ cycleArc L (by omega) a r :=
        Finset.mem_image.mpr ⟨⟨0, hr_pos⟩, Finset.mem_univ _,
          Fin.ext (by dsimp; exact Nat.mod_eq_of_lt a.isLt)⟩
      simp [ind, ha_arc, hy_out] at hind
    have hge2 := (numComp_ge_two_iff (fun u v : s => altCycleRel L u.1 v.1)).mpr
      ⟨⟨a, ha_in⟩, ⟨y, hy⟩, hq_ne⟩
    omega
  have hr_eq : r = s.card := by
    rw [hs_eq, cycleArc_card (by omega) a hr_le]
  exact ⟨a, hr_eq ▸ hs_eq⟩

private instance alternatingBefore_decidable {k : ℕ} (startsUp : Bool) :
    DecidableRel (alternatingBefore (k := k) startsUp) := by
  intro i j; unfold alternatingBefore; infer_instance

private def pathKey (startsUp : Bool) (k : ℕ) : List (List Bool) :=
  cardKey (alternatingBefore (k := k) startsUp) Finset.univ

private theorem cycleArc_cardKey {L : ℕ} (hL : 2 ≤ L) (a : Fin (2 * L))
    {k : ℕ} (hk : k < 2 * L) :
    cardKey (altCycleRel L) (cycleArc L (by omega) a k) =
      pathKey (decide (a.val % 2 = 1)) k := by
  let toArc : Fin k → cycleArc L (by omega) a k := fun d =>
    ⟨⟨(a.val + d.val) % (2 * L), Nat.mod_lt _ (by omega)⟩,
      Finset.mem_image_of_mem _ (Finset.mem_univ d)⟩
  have hinj : Function.Injective toArc := by
    intro d₁ d₂ h
    have hv := congrArg (fun x => x.1.val) h
    dsimp [toArc] at hv
    have h1 := d₁.isLt; have h2 := d₂.isLt; have ha := a.isLt
    apply Fin.ext
    by_cases hlt1 : a.val + d₁.val < 2 * L <;> by_cases hlt2 : a.val + d₂.val < 2 * L
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2] at hv; omega
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hlt2] at hv; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)] at hv; omega
  have hsurj : Function.Surjective toArc := by
    rintro ⟨x, hx⟩
    rcases Finset.mem_image.mp hx with ⟨d, _, rfl⟩
    exact ⟨d, rfl⟩
  let eqv0 : Fin k ≃ cycleArc L (by omega) a k := Equiv.ofBijective toArc ⟨hinj, hsurj⟩
  let eqv : (Finset.univ : Finset (Fin k)) ≃ cycleArc L (by omega) a k :=
    { toFun := fun d => eqv0 d.1
      invFun := fun x => ⟨eqv0.symm x, Finset.mem_univ _⟩
      left_inv := fun d => Subtype.ext (eqv0.symm_apply_apply d.1)
      right_inv := fun x => eqv0.apply_symm_apply x }
  have hstep : ∀ d₁ d₂ : Fin k,
      ((a.val + d₁.val) % (2 * L) + 1) % (2 * L) = (a.val + d₂.val) % (2 * L) ↔
        d₁.val + 1 = d₂.val := by
    intro d₁ d₂
    have h1 := d₁.isLt; have h2 := d₂.isLt; have ha := a.isLt
    have hsimp : ((a.val + d₁.val) % (2 * L) + 1) % (2 * L) = (a.val + (d₁.val + 1)) % (2 * L) := by
      rw [Nat.add_mod, Nat.mod_mod, ← Nat.add_mod, add_assoc]
    rw [hsimp]
    by_cases hlt1 : a.val + (d₁.val + 1) < 2 * L <;> by_cases hlt2 : a.val + d₂.val < 2 * L
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_of_lt hlt2]; omega
    · rw [Nat.mod_eq_of_lt hlt1, Nat.mod_eq_sub_mod (by omega),
        Nat.mod_eq_of_lt (by omega)]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_of_lt hlt2]; omega
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega),
        Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  let iso : (fun d₁ d₂ : (Finset.univ : Finset (Fin k)) =>
      alternatingBefore (decide (a.val % 2 = 1)) d₁.1 d₂.1) ≃r
      (fun x y : cycleArc L (by omega) a k => altCycleRel L x.1 y.1) :=
    { toEquiv := eqv
      map_rel_iff' := @fun d₁ d₂ => by
        change altCycleRel L (eqv d₁).1 (eqv d₂).1 ↔
          alternatingBefore (decide (a.val % 2 = 1)) d₁.1 d₂.1
        have heq1 : (eqv d₁).1 = (toArc d₁.1).1 := rfl
        have heq2 : (eqv d₂).1 = (toArc d₂.1).1 := rfl
        rw [heq1, heq2]
        unfold altCycleRel alternatingBefore
        dsimp [toArc]
        rw [hstep d₁.1 d₂.1, hstep d₂.1 d₁.1, and_comm]
        apply and_congr Iff.rfl
        have hmod2 := Nat.mod_mod_of_dvd (a.val + d₁.1.val) (dvd_mul_right 2 L)
        rw [hmod2]
        by_cases ha1 : a.val % 2 = 1 <;> simp [ha1] <;> omega }
  exact (cardKey_eq_of_relIso iso).symm

private theorem altCycleRel_connected_keyCount {L : ℕ} (hL : 2 ≤ L) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < 2 * L) (K : List (List Bool))
    (hconn : numComp (matRel K) = 1) :
    keyCount (altCycleRel L) k K =
      (if pathKey true k = K then L else 0) + (if pathKey false k = K then L else 0) := by
  unfold keyCount
  let S := ((Finset.univ : Finset (Fin (2 * L))).powersetCard k).filter
    (fun s => cardKey (altCycleRel L) s = K)
  let A := (Finset.univ : Finset (Fin (2 * L))).filter
    (fun a => pathKey (decide (a.val % 2 = 1)) k = K)
  have hS_eq : S = A.image (fun a => cycleArc L (by omega) a k) := by
    ext s
    simp only [S, A, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_image, Finset.mem_univ]
    constructor
    · rintro ⟨hsc, hks⟩
      have hsc_comp : numComp (fun x y : s => altCycleRel L x.1 y.1) = 1 := by
        obtain ⟨e⟩ := cardKey_relIso_matRel (altCycleRel L) s
        rw [← numComp_congr e, hks, hconn]
      obtain ⟨a, ha_eq⟩ := connected_subset_eq_cycleArc hL s (by omega) (by omega) hsc_comp
      rw [hsc] at ha_eq
      refine ⟨a, ?_, ha_eq.symm⟩
      rw [← hks, ha_eq]
      exact (cycleArc_cardKey hL a hk).symm
    · rintro ⟨a, haK, rfl⟩
      exact ⟨cycleArc_card (by omega) a (by omega), (cycleArc_cardKey hL a hk).trans haK⟩
  change S.card = _
  rw [hS_eq, Finset.card_image_of_injective _ (cycleArc_inj (by omega) hk1 hk)]
  have hodd_card : ((Finset.univ : Finset (Fin (2 * L))).filter fun a => a.val % 2 = 1).card = L := by
    have heq : ((Finset.univ : Finset (Fin (2 * L))).filter fun a => a.val % 2 = 1) =
        (Finset.univ : Finset (Fin L)).image (fun i => ⟨2 * i.val + 1, by omega⟩) := by
      ext a
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
      exact ⟨fun h => ⟨⟨a.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
        fun ⟨i, hi⟩ => by rw [← hi]; dsimp; omega⟩
    rw [heq, Finset.card_image_of_injective _ (fun i j h => by
      have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)),
      Finset.card_univ, Fintype.card_fin]
  have heven_card : ((Finset.univ : Finset (Fin (2 * L))).filter fun a => a.val % 2 = 0).card = L := by
    have hnot : (Finset.univ.filter fun a : Fin (2 * L) => a.val % 2 = 0) =
        Finset.univ.filter fun a : Fin (2 * L) => ¬ a.val % 2 = 1 := by
      ext a; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; omega
    rw [hnot]
    have htot := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (Fin (2 * L))))
      (fun a : Fin (2 * L) => a.val % 2 = 1)
    rw [Finset.card_univ, Fintype.card_fin, hodd_card] at htot
    omega
  rw [Finset.card_filter]
  have hsplit : ∀ a : Fin (2 * L),
      (if pathKey (decide (a.val % 2 = 1)) k = K then 1 else 0) =
        (if a.val % 2 = 1 then if pathKey true k = K then 1 else 0 else 0) +
        (if a.val % 2 = 0 then if pathKey false k = K then 1 else 0 else 0) := by
    intro a
    by_cases h : a.val % 2 = 1
    · simp [h]
    · simp [show a.val % 2 = 0 by omega]
  simp_rw [hsplit, Finset.sum_add_distrib]
  have h1 : (∑ a : Fin (2 * L), if a.val % 2 = 1 then if pathKey true k = K then 1 else 0 else 0) =
      if pathKey true k = K then L else 0 := by
    split_ifs <;> simp [hodd_card]
  have h2 : (∑ a : Fin (2 * L), if a.val % 2 = 0 then if pathKey false k = K then 1 else 0 else 0) =
      if pathKey false k = K then L else 0 := by
    split_ifs <;> simp [heven_card]
  rw [h1, h2]

private theorem altCycleDisjRel_connected_keyCount {m : ℕ} (hm : 2 ≤ m) {k : ℕ}
    (hk1 : 1 ≤ k) (hk : k < 2 * m) (K : List (List Bool))
    (hconn : numComp (matRel K) = 1) :
    keyCount (altCycleDisjRel m) k K = keyCount (altCycleRel (2 * m)) k K := by
  let embL : Fin (2 * m) → Fin (4 * m) := fun x => ⟨x.val, by omega⟩
  let embR : Fin (2 * m) → Fin (4 * m) := fun x => ⟨2 * m + x.val, by omega⟩
  have hinjL : Function.Injective embL := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin (4 * m) → ℕ) h)
  have hinjR : Function.Injective embR := fun a b h => by
    have hv := congrArg (Fin.val : Fin (4 * m) → ℕ) h; dsimp [embR] at hv; exact Fin.ext (by omega)
  have hkeyL : ∀ u : Finset (Fin (2 * m)),
      cardKey (altCycleDisjRel m) (u.image embL) = cardKey (altCycleRel m) u := by
    intro u
    let iso : (fun a b : u => altCycleRel m a.1 b.1) ≃r
        (fun a b : u.image embL => altCycleDisjRel m a.1 b.1) :=
      { toEquiv :=
          { toFun := fun a => ⟨embL a.1, Finset.mem_image_of_mem embL a.2⟩
            invFun := fun b =>
              have hblt : b.1.val < 2 * m := by
                rcases Finset.mem_image.mp b.2 with ⟨a, _, hab⟩
                rw [← hab]; exact a.isLt
              ⟨⟨b.1.val, hblt⟩, by
                rcases Finset.mem_image.mp b.2 with ⟨a, ha, hab⟩
                have : (⟨b.1.val, hblt⟩ : Fin (2 * m)) = a :=
                  Fin.ext (congrArg (Fin.val : Fin (4 * m) → ℕ) hab).symm
                rwa [this]⟩
            left_inv := fun a => Subtype.ext (Fin.ext rfl)
            right_inv := fun b => Subtype.ext (Fin.ext rfl) }
        map_rel_iff' := @fun a b => by
          change altCycleDisjRel m (embL a.1) (embL b.1) ↔ altCycleRel m a.1 b.1
          unfold altCycleDisjRel embL
          constructor
          · rintro (⟨_, _, h⟩ | ⟨ha, _, _⟩)
            · exact h
            · simp only at ha; omega
          · intro h; exact Or.inl ⟨a.1.isLt, b.1.isLt, h⟩ }
    exact (cardKey_eq_of_relIso iso).symm
  have hkeyR : ∀ u : Finset (Fin (2 * m)),
      cardKey (altCycleDisjRel m) (u.image embR) = cardKey (altCycleRel m) u := by
    intro u
    let iso : (fun a b : u => altCycleRel m a.1 b.1) ≃r
        (fun a b : u.image embR => altCycleDisjRel m a.1 b.1) :=
      { toEquiv :=
          { toFun := fun a => ⟨embR a.1, Finset.mem_image_of_mem embR a.2⟩
            invFun := fun b => ⟨⟨b.1.val - 2 * m, by omega⟩, by
              rcases Finset.mem_image.mp b.2 with ⟨a, ha, hab⟩
              have hv := congrArg (Fin.val : Fin (4 * m) → ℕ) hab; dsimp [embR] at hv
              have : (⟨b.1.val - 2 * m, by omega⟩ : Fin (2 * m)) = a := Fin.ext (by dsimp; omega)
              rwa [this]⟩
            left_inv := fun a => Subtype.ext (Fin.ext (by dsimp [embR]; omega))
            right_inv := fun b => by
              apply Subtype.ext; apply Fin.ext
              rcases Finset.mem_image.mp b.2 with ⟨a, _, hab⟩
              have hv := congrArg (Fin.val : Fin (4 * m) → ℕ) hab; dsimp [embR] at hv ⊢; omega }
        map_rel_iff' := @fun a b => by
          change altCycleDisjRel m (embR a.1) (embR b.1) ↔ altCycleRel m a.1 b.1
          unfold altCycleDisjRel embR
          constructor
          · rintro (⟨ha, _, _⟩ | ⟨_, _, h⟩)
            · simp only at ha; omega
            · convert h using 1 <;> (apply Fin.ext; simp only; omega)
          · intro h
            right
            refine ⟨by simp only; omega, by simp only; omega, ?_⟩
            convert h using 1 <;> (apply Fin.ext; simp only; omega) }
    exact (cardKey_eq_of_relIso iso).symm
  let S := ((Finset.univ : Finset (Fin (4 * m))).powersetCard k).filter
    (fun s => cardKey (altCycleDisjRel m) s = K)
  let SL := (((Finset.univ : Finset (Fin (2 * m))).powersetCard k).filter
    (fun u => cardKey (altCycleRel m) u = K)).image (Finset.image embL)
  let SR := (((Finset.univ : Finset (Fin (2 * m))).powersetCard k).filter
    (fun u => cardKey (altCycleRel m) u = K)).image (Finset.image embR)
  have hS_eq : S = SL ∪ SR := by
    ext s
    simp only [S, SL, SR, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_powersetCard, Finset.subset_univ, true_and]
    constructor
    · rintro ⟨hsc, hks⟩
      have hsc_comp : numComp (fun x y : s => altCycleDisjRel m x.1 y.1) = 1 := by
        obtain ⟨e⟩ := cardKey_relIso_matRel (altCycleDisjRel m) s
        rw [← numComp_congr e, hks, hconn]
      have hpure : (∀ x ∈ s, x.val < 2 * m) ∨ (∀ x ∈ s, 2 * m ≤ x.val) := by
        by_contra hmix
        push Not at hmix
        rcases hmix with ⟨⟨x, hx, hxge⟩, ⟨y, hy, hylt⟩⟩
        let side : Quot (undirEdge (fun u v : s => altCycleDisjRel m u.1 v.1)) → Bool :=
          Quot.lift (fun u => decide (u.1.val < 2 * m)) (fun u v huv => by
            apply decide_eq_decide.mpr
            rcases huv with (⟨hu, hv, _⟩ | ⟨hu, hv, _⟩) | (⟨hv, hu, _⟩ | ⟨hv, hu, _⟩) <;>
              exact ⟨fun _ => by omega, fun _ => by omega⟩)
        have hne : Quot.mk (undirEdge (fun u v : s => altCycleDisjRel m u.1 v.1)) ⟨x, hx⟩ ≠
            Quot.mk (undirEdge (fun u v : s => altCycleDisjRel m u.1 v.1)) ⟨y, hy⟩ := by
          intro h
          have hs' := congrArg side h
          simp [side, hylt, show ¬ x.val < 2 * m by omega] at hs'
        have hge2 := (numComp_ge_two_iff (fun u v : s => altCycleDisjRel m u.1 v.1)).mpr
          ⟨⟨x, hx⟩, ⟨y, hy⟩, hne⟩
        omega
      rcases hpure with hL | hR
      · left
        let u : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => embL i ∈ s)
        have hu_img : u.image embL = s := by
          ext x
          simp only [u, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx => ⟨⟨x.val, hL x hx⟩, hx, Fin.ext rfl⟩⟩
        refine ⟨u, ⟨?_, ?_⟩, hu_img⟩
        · rw [← Finset.card_image_of_injective u hinjL, hu_img, hsc]
        · rw [← hkeyL u, hu_img, hks]
      · right
        let u : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => embR i ∈ s)
        have hu_img : u.image embR = s := by
          ext x
          simp only [u, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
          exact ⟨fun ⟨i, hi, hix⟩ => hix ▸ hi, fun hx =>
            ⟨⟨x.val - 2 * m, by omega⟩, by
              have hxe : embR ⟨x.val - 2 * m, by omega⟩ = x :=
                Fin.ext (by dsimp [embR]; have := hR x hx; omega)
              rwa [hxe], Fin.ext (by dsimp [embR]; have := hR x hx; omega)⟩⟩
        refine ⟨u, ⟨?_, ?_⟩, hu_img⟩
        · rw [← Finset.card_image_of_injective u hinjR, hu_img, hsc]
        · rw [← hkeyR u, hu_img, hks]
    · rintro (⟨u, ⟨huc, huK⟩, rfl⟩ | ⟨u, ⟨huc, huK⟩, rfl⟩)
      · exact ⟨by rw [Finset.card_image_of_injective _ hinjL, huc], (hkeyL u).trans huK⟩
      · exact ⟨by rw [Finset.card_image_of_injective _ hinjR, huc], (hkeyR u).trans huK⟩
  have hdisj : Disjoint SL SR := by
    rw [Finset.disjoint_left]
    intro s h1 h2
    rcases Finset.mem_image.mp h1 with ⟨u₁, hu₁, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨u₂, _, heq⟩
    have hcard : u₁.card = k := (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hu₁).1).2
    obtain ⟨i, hi⟩ := Finset.card_pos.mp (by omega : 0 < u₁.card)
    have hmem : embL i ∈ u₂.image embR := heq ▸ Finset.mem_image_of_mem embL hi
    rcases Finset.mem_image.mp hmem with ⟨j, _, hj⟩
    have hv := congrArg Fin.val hj
    dsimp [embL, embR] at hv
    omega
  change S.card = _
  rw [hS_eq, Finset.card_union_of_disjoint hdisj,
    Finset.card_image_of_injective _ (Finset.image_injective hinjL),
    Finset.card_image_of_injective _ (Finset.image_injective hinjR)]
  change keyCount (altCycleRel m) k K + keyCount (altCycleRel m) k K = _
  rw [altCycleRel_connected_keyCount hm hk1 hk K hconn,
    altCycleRel_connected_keyCount (L := 2 * m) (by omega) hk1 (by omega) K hconn]
  split_ifs <;> omega

private theorem keyCount_congr {n₁ n₂ : ℕ} {r : Fin n₁ → Fin n₁ → Prop} {s : Fin n₂ → Fin n₂ → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) (k : ℕ) (K : List (List Bool)) :
    keyCount r k K = keyCount s k K := by
  unfold keyCount
  refine Finset.card_bij (fun u _ => u.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hu ⊢
    refine ⟨by simpa using hu.1, ?_⟩
    let iso : (fun a b : u => r a.1 b.1) ≃r
        (fun a b : u.map e.toEquiv.toEmbedding => s a.1 b.1) :=
      { toEquiv :=
          { toFun := fun a => ⟨e a.1, Finset.mem_map.mpr ⟨a.1, a.2, rfl⟩⟩
            invFun := fun b => ⟨e.symm b.1, by
              rcases Finset.mem_map.mp b.2 with ⟨a, ha, hab⟩
              rw [← hab]
              simpa using ha⟩
            left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
            right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }
        map_rel_iff' := @fun a b => e.map_rel_iff }
    rw [← cardKey_eq_of_relIso iso, hu.2]
  · intro u₁ _ u₂ _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro v hv
    refine ⟨v.map e.symm.toEquiv.toEmbedding, ?_, by
      ext y; simp only [Finset.mem_map, Equiv.toEmbedding_apply]
      exact ⟨fun ⟨x, ⟨z, hz, hzx⟩, hxy⟩ => by simpa [← hxy, ← hzx] using hz,
        fun hy => ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩⟩⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hv ⊢
    refine ⟨by simpa using hv.1, ?_⟩
    let iso : (fun a b : v.map e.symm.toEquiv.toEmbedding => r a.1 b.1) ≃r
        (fun a b : v => s a.1 b.1) :=
      { toEquiv :=
          { toFun := fun a => ⟨e a.1, by
              rcases Finset.mem_map.mp a.2 with ⟨y, hy, hya⟩
              rw [← hya]
              simpa using hy⟩
            invFun := fun b => ⟨e.symm b.1, Finset.mem_map.mpr ⟨b.1, b.2, rfl⟩⟩
            left_inv := fun a => Subtype.ext (e.symm_apply_apply a.1)
            right_inv := fun b => Subtype.ext (e.apply_symm_apply b.1) }
        map_rel_iff' := @fun a b => e.map_rel_iff }
    rw [cardKey_eq_of_relIso iso, hv.2]

private def boundMaskSubset (n : ℕ) (hb ht : Bool) : Finset (Fin (n + 2)) :=
  (Finset.univ : Finset (Fin (n + 2))).filter fun x =>
    (x.val = 0 → hb = true) ∧ (x.val = n + 1 → ht = true)

private def liftKey (hb ht : Bool) (K : List (List Bool)) : List (List Bool) :=
  cardKey (addBoundsRel (matRel K)) (boundMaskSubset K.length hb ht)

private theorem cardKey_addBounds_eq_liftKey {M : ℕ} (R : Fin M → Fin M → Prop) [DecidableRel R]
    (S : Finset (Fin (M + 2))) :
    let hb := decide ((0 : Fin (M + 2)) ∈ S)
    let ht := decide ((⟨M + 1, by omega⟩ : Fin (M + 2)) ∈ S)
    let S_int : Finset (Fin M) := Finset.univ.filter fun x => ⟨x.val + 1, by omega⟩ ∈ S
    cardKey (addBoundsRel R) S = liftKey hb ht (cardKey R S_int) := by
  intro hb ht S_int
  let K := cardKey R S_int
  obtain ⟨eInt⟩ : Nonempty (matRel K ≃r fun a b : S_int => R a.1 b.1) :=
    cardKey_relIso_matRel R S_int
  let B := boundMaskSubset K.length hb ht
  let fwd : B → S := fun x =>
    if h0 : x.1.val = 0 then
      ⟨0, of_decide_eq_true ((Finset.mem_filter.mp x.2).2.1 h0)⟩
    else if htop : x.1.val = K.length + 1 then
      ⟨⟨M + 1, by omega⟩, of_decide_eq_true ((Finset.mem_filter.mp x.2).2.2 htop)⟩
    else
      let i : Fin K.length := ⟨x.1.val - 1, by omega⟩
      ⟨⟨(eInt i).1.val + 1, by omega⟩, (Finset.mem_filter.mp (eInt i).2).2⟩
  let bwd : S → B := fun y =>
    if h0 : y.1.val = 0 then
      ⟨0, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun _ => decide_eq_true (by have : y.1 = 0 := Fin.ext h0; exact this ▸ y.2),
         fun h => by dsimp at h; omega⟩⟩⟩
    else if htop : y.1.val = M + 1 then
      ⟨⟨K.length + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun h => by dsimp at h; omega,
         fun _ => decide_eq_true (by
           have : y.1 = ⟨M + 1, by omega⟩ := Fin.ext htop; exact this ▸ y.2)⟩⟩⟩
    else
      let j : S_int := ⟨⟨y.1.val - 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _, by
        have hy : (⟨y.1.val - 1 + 1, by omega⟩ : Fin (M + 2)) = y.1 := Fin.ext (by dsimp; omega)
        rw [hy]; exact y.2⟩⟩
      ⟨⟨(eInt.symm j).val + 1, by omega⟩, Finset.mem_filter.mpr ⟨Finset.mem_univ _,
        ⟨fun h => by dsimp at h; omega,
         fun h => by dsimp at h; have := (eInt.symm j).isLt; omega⟩⟩⟩
  have hleft : Function.LeftInverse bwd fwd := by
    intro x
    dsimp only [fwd, bwd]
    by_cases h0 : x.1.val = 0
    · simp only [h0, ↓reduceDIte, Fin.val_zero]; exact Subtype.ext (Fin.ext h0.symm)
    · by_cases htop : x.1.val = K.length + 1
      · simp only [htop, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        exact Subtype.ext (Fin.ext htop.symm)
      · simp only [h0, htop, ↓reduceDIte]
        have h1 : ¬ (eInt ⟨x.1.val - 1, by omega⟩).1.val + 1 = 0 := by omega
        have h2 : ¬ (eInt ⟨x.1.val - 1, by omega⟩).1.val + 1 = M + 1 := by
          have := (eInt ⟨x.1.val - 1, by omega⟩).1.isLt; omega
        simp only [h1, h2, ↓reduceDIte]
        apply Subtype.ext; apply Fin.ext; dsimp
        let i0 : Fin K.length := ⟨x.1.val - 1, by omega⟩
        have hj : ∀ (hmem : (⟨(eInt i0).1.val + 1 - 1, by omega⟩ : Fin M) ∈ S_int),
            (⟨⟨(eInt i0).1.val + 1 - 1, by omega⟩, hmem⟩ : S_int) = eInt i0 :=
          fun _ => Subtype.ext (Fin.ext (by dsimp))
        change (eInt.symm ⟨⟨(eInt i0).1.val + 1 - 1, by omega⟩, _⟩).val + 1 = x.1.val
        rw [hj _, eInt.symm_apply_apply]
        dsimp [i0]; omega
  have hright : Function.RightInverse bwd fwd := by
    intro y
    dsimp only [fwd, bwd]
    by_cases h0 : y.1.val = 0
    · simp only [h0, ↓reduceDIte, Fin.val_zero]; exact Subtype.ext (Fin.ext h0.symm)
    · by_cases htop : y.1.val = M + 1
      · simp only [htop, ↓reduceDIte, Nat.add_eq_zero_iff, one_ne_zero, and_false]
        exact Subtype.ext (Fin.ext htop.symm)
      · simp only [h0, htop, ↓reduceDIte]
        refine Eq.trans (dite_eq_right (by omega)) (Eq.trans (dite_eq_right ?_) ?_)
        · exact Nat.ne_of_lt (Nat.add_lt_add_right (Fin.isLt _) 1)
        · apply Subtype.ext; apply Fin.ext; dsimp
          rw [eInt.apply_symm_apply]
          dsimp; omega
  let iso : (fun x y : B => addBoundsRel (matRel K) x.1 y.1) ≃r
      (fun x y : S => addBoundsRel R x.1 y.1) :=
    { toEquiv := ⟨fwd, bwd, hleft, hright⟩
      map_rel_iff' := @fun x y => by
        change addBoundsRel R (fwd x).1 (fwd y).1 ↔ addBoundsRel (matRel K) x.1 y.1
        dsimp only [fwd]
        have hxlt := x.1.isLt; have hylt := y.1.isLt
        by_cases hx0 : x.1.val = 0 <;> by_cases hxt : x.1.val = K.length + 1 <;>
          by_cases hy0 : y.1.val = 0 <;> by_cases hyt : y.1.val = K.length + 1
        all_goals try omega
        all_goals simp only [hx0, hxt, hy0, hyt, ↓reduceDIte,
          Nat.add_eq_zero_iff, one_ne_zero, and_false]
        · unfold addBoundsRel
          have h0M : (0 : Fin (M + 2)).val = 0 := rfl
          constructor <;> (rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨⟨h, _⟩, _, _⟩) <;> omega)
        · unfold addBoundsRel
          constructor <;> intro _
          · exact Or.inl ⟨hx0, by omega⟩
          · exact Or.inl ⟨rfl, by dsimp; omega⟩
        · unfold addBoundsRel
          constructor <;> intro _
          · exact Or.inl ⟨hx0, by omega⟩
          · exact Or.inl ⟨rfl, by dsimp; omega⟩
        · unfold addBoundsRel
          constructor <;>
            (rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;>
              (have h' := h; (try dsimp at h'); omega))
        · unfold addBoundsRel
          constructor <;>
            (rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;>
              (have h' := h; (try dsimp at h'); omega))
        · unfold addBoundsRel
          constructor <;>
            (rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;>
              (have h' := h; (try dsimp at h'); omega))
        · unfold addBoundsRel
          have h0M : (0 : Fin (M + 2)).val = 0 := rfl
          constructor <;> (rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩) <;> omega)
        · unfold addBoundsRel
          constructor <;> intro _
          · exact Or.inr (Or.inl ⟨by omega, hyt⟩)
          · exact Or.inr (Or.inl ⟨by have := (eInt ⟨x.1.val - 1, by omega⟩).1.isLt; dsimp; omega, rfl⟩)
        · unfold addBoundsRel
          have hxe := (eInt ⟨x.1.val - 1, by omega⟩).1.isLt
          have hye := (eInt ⟨y.1.val - 1, by omega⟩).1.isLt
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hR⟩)
            · dsimp at h; omega
            · dsimp at h; omega
            · right; right
              refine ⟨⟨by omega, by omega⟩, ⟨by omega, by omega⟩, ?_⟩
              have hR' : R (eInt ⟨x.1.val - 1, by omega⟩).1 (eInt ⟨y.1.val - 1, by omega⟩).1 := by
                convert hR using 1 <;> (apply Fin.ext; dsimp)
              exact eInt.map_rel_iff.mp hR'
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hM⟩)
            · omega
            · omega
            · right; right
              refine ⟨⟨by dsimp; omega, by dsimp; omega⟩,
                ⟨by dsimp; omega, by dsimp; omega⟩, ?_⟩
              have hR' := eInt.map_rel_iff.mpr hM
              convert hR' using 1 <;> (apply Fin.ext; dsimp) }
  exact (cardKey_eq_of_relIso iso).symm

private theorem keyCount_addBounds_eq {M k : ℕ} (R₁ R₂ : Fin M → Fin M → Prop)
    [DecidableRel R₁] [DecidableRel R₂]
    (h : ∀ j ≤ k, ∀ K, keyCount R₁ j K = keyCount R₂ j K)
    (Target : List (List Bool)) :
    keyCount (addBoundsRel R₁) k Target = keyCount (addBoundsRel R₂) k Target := by
  have hsplit : ∀ (R : Fin M → Fin M → Prop) [DecidableRel R],
      keyCount (addBoundsRel R) k Target =
        ∑ p : Bool × Bool,
          if p.1.toNat + p.2.toNat ≤ k then
            (((Finset.univ : Finset (Fin M)).powersetCard (k - p.1.toNat - p.2.toNat)).filter
              (fun u => liftKey p.1 p.2 (cardKey R u) = Target)).card
          else 0 := by
    intro R _
    unfold keyCount
    let All := ((Finset.univ : Finset (Fin (M + 2))).powersetCard k).filter
      (fun S => cardKey (addBoundsRel R) S = Target)
    let bits : Finset (Fin (M + 2)) → Bool × Bool := fun S =>
      (decide ((0 : Fin (M + 2)) ∈ S), decide ((⟨M + 1, by omega⟩ : Fin (M + 2)) ∈ S))
    have hpart : All.card = ∑ p : Bool × Bool, (All.filter (fun S => bits S = p)).card := by
      rw [← Finset.card_biUnion]
      · congr 1; ext S; simp
      · intro p₁ _ p₂ _ hne
        change Disjoint _ _
        rw [Finset.disjoint_left]
        intro S h1 h2
        exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
    change All.card = _
    rw [hpart]
    apply Finset.sum_congr rfl
    rintro ⟨hb, ht⟩ _
    let embM : Fin M → Fin (M + 2) := fun x => ⟨x.val + 1, by omega⟩
    have hembM_inj : Function.Injective embM := fun a b h => by
      have hv := congrArg Fin.val h; dsimp [embM] at hv; exact Fin.ext (by omega)
    let mkSet : Finset (Fin M) → Finset (Fin (M + 2)) := fun u =>
      (if hb then {0} else ∅) ∪ (if ht then {⟨M + 1, by omega⟩} else ∅) ∪ u.image embM
    have hmk_card : ∀ u : Finset (Fin M), (mkSet u).card = hb.toNat + ht.toNat + u.card := by
      intro u
      have hd1 : Disjoint (if hb then ({0} : Finset (Fin (M + 2))) else ∅)
          (if ht then {⟨M + 1, by omega⟩} else ∅) := by
        cases hb <;> cases ht <;> simp
      have hd2 : Disjoint ((if hb then ({0} : Finset (Fin (M + 2))) else ∅) ∪
          (if ht then {⟨M + 1, by omega⟩} else ∅)) (u.image embM) := by
        rw [Finset.disjoint_left]
        intro x hx1 hx2
        rcases Finset.mem_image.mp hx2 with ⟨a, _, rfl⟩
        rcases Finset.mem_union.mp hx1 with h1 | h2
        · cases hb <;> simp at h1
          have hv := congrArg Fin.val h1; dsimp [embM] at hv; omega
        · cases ht <;> simp at h2
          have hv := congrArg Fin.val h2; dsimp [embM] at hv; omega
      dsimp only [mkSet]
      rw [Finset.card_union_of_disjoint hd2, Finset.card_union_of_disjoint hd1,
        Finset.card_image_of_injective _ hembM_inj]
      cases hb <;> cases ht <;> simp
    have hmk_bits : ∀ u : Finset (Fin M), bits (mkSet u) = (hb, ht) := by
      intro u
      have h0_not : (0 : Fin (M + 2)) ∉ u.image embM := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
        have hv := congrArg Fin.val ha; dsimp [embM] at hv; omega
      have ht_not : (⟨M + 1, by omega⟩ : Fin (M + 2)) ∉ u.image embM := by
        intro hm; rcases Finset.mem_image.mp hm with ⟨a, _, ha⟩
        have hv := congrArg Fin.val ha; dsimp [embM] at hv; omega
      have h0t : (0 : Fin (M + 2)) ≠ ⟨M + 1, by omega⟩ := by
        intro h; have hv := congrArg Fin.val h; simp only [Fin.val_zero] at hv; omega
      cases hb <;> cases ht <;> simp [bits, mkSet, h0_not, ht_not, h0t, h0t.symm]
    have hmk_int : ∀ u : Finset (Fin M),
        (Finset.univ.filter fun x : Fin M => embM x ∈ mkSet u) = u := by
      intro u
      ext x
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, mkSet, Finset.mem_union,
        Finset.mem_image]
      constructor
      · rintro ((h1 | h2) | ⟨a, ha, hax⟩)
        · cases hb <;> simp at h1
          have hv := congrArg Fin.val h1; dsimp [embM] at hv; omega
        · cases ht <;> simp at h2
          have hv := congrArg Fin.val h2; dsimp [embM] at hv; omega
        · exact hembM_inj hax ▸ ha
      · intro hx; exact Or.inr ⟨x, hx, rfl⟩
    have hS_decomp : ∀ S : Finset (Fin (M + 2)), bits S = (hb, ht) →
        mkSet (Finset.univ.filter fun x : Fin M => embM x ∈ S) = S := by
      intro S hbits
      have h0_iff : (0 : Fin (M + 2)) ∈ S ↔ hb = true := by
        have h1 : decide ((0 : Fin (M + 2)) ∈ S) = hb := (Prod.mk.inj hbits).1
        rw [← h1, decide_eq_true_eq]
      have ht_iff : (⟨M + 1, by omega⟩ : Fin (M + 2)) ∈ S ↔ ht = true := by
        have h2 : decide ((⟨M + 1, by omega⟩ : Fin (M + 2)) ∈ S) = ht := (Prod.mk.inj hbits).2
        rw [← h2, decide_eq_true_eq]
      ext x
      simp only [mkSet, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro ((h1 | h2) | ⟨a, ha, rfl⟩)
        · cases hb <;> simp at h1; subst h1; exact h0_iff.mpr rfl
        · cases ht <;> simp at h2; subst h2; exact ht_iff.mpr rfl
        · exact ha
      · intro hx
        by_cases hx0 : x.val = 0
        · left; left
          have hx' : x = 0 := Fin.ext hx0
          have hbt : hb = true := h0_iff.mp (hx' ▸ hx)
          simp [hbt, hx']
        · by_cases hxt : x.val = M + 1
          · left; right
            have hx' : x = ⟨M + 1, by omega⟩ := Fin.ext hxt
            have htt : ht = true := ht_iff.mp (hx' ▸ hx)
            simp [htt, hx']
          · right
            have hxlt := x.isLt
            refine ⟨⟨x.val - 1, by omega⟩, ?_, Fin.ext (by dsimp [embM]; omega)⟩
            have hxe : embM ⟨x.val - 1, by omega⟩ = x := Fin.ext (by dsimp [embM]; omega)
            rwa [hxe]
    dsimp only
    split_ifs with hle
    · refine Finset.card_bij (fun S _ => Finset.univ.filter fun x : Fin M => embM x ∈ S) ?_ ?_ ?_
      · intro S hS
        simp only [All, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hS
        have hdec := hS_decomp S hS.2
        have hcard := hmk_card (Finset.univ.filter fun x : Fin M => embM x ∈ S)
        rw [hdec, hS.1.1] at hcard
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        refine ⟨by omega, ?_⟩
        have hlift := cardKey_addBounds_eq_liftKey R S
        have h1 : decide ((0 : Fin (M + 2)) ∈ S) = hb := (Prod.mk.inj hS.2).1
        have h2 : decide ((⟨M + 1, by omega⟩ : Fin (M + 2)) ∈ S) = ht := (Prod.mk.inj hS.2).2
        dsimp only at hlift
        rw [h1, h2] at hlift
        exact hlift.symm.trans hS.1.2
      · intro S₁ hS₁ S₂ hS₂ heq
        rw [← hS_decomp S₁ (Finset.mem_filter.mp hS₁).2,
            ← hS_decomp S₂ (Finset.mem_filter.mp hS₂).2, heq]
      · intro u hu
        simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hu
        refine ⟨mkSet u, ?_, hmk_int u⟩
        simp only [All, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
        have hbits := hmk_bits u
        have hlift := cardKey_addBounds_eq_liftKey R (mkSet u)
        dsimp only at hlift
        have h1 : decide ((0 : Fin (M + 2)) ∈ mkSet u) = hb := (Prod.mk.inj hbits).1
        have h2 : decide ((⟨M + 1, by omega⟩ : Fin (M + 2)) ∈ mkSet u) = ht := (Prod.mk.inj hbits).2
        rw [h1, h2] at hlift
        have hint : (Finset.univ.filter fun x : Fin M => (⟨x.val + 1, by omega⟩ : Fin (M + 2)) ∈ mkSet u) = u :=
          hmk_int u
        rw [hint] at hlift
        exact ⟨⟨by rw [hmk_card u, hu.1]; omega, hlift.trans hu.2⟩, hbits⟩
    · apply Finset.card_eq_zero.mpr
      apply Finset.filter_eq_empty_iff.mpr
      intro S hS hbits
      have hcard := hmk_card (Finset.univ.filter fun x : Fin M => embM x ∈ S)
      rw [hS_decomp S hbits, (Finset.mem_powersetCard.mp (Finset.mem_filter.mp hS).1).2] at hcard
      omega
  rw [hsplit R₁, hsplit R₂]
  apply Finset.sum_congr rfl
  rintro ⟨hb, ht⟩ _
  dsimp only
  split_ifs with hle
  · let j := k - hb.toNat - ht.toNat
    have hj : j ≤ k := by omega
    let Keys : Finset (List (List Bool)) :=
      ((Finset.univ : Finset (Fin M)).powersetCard j).image (cardKey R₁) ∪
      ((Finset.univ : Finset (Fin M)).powersetCard j).image (cardKey R₂)
    have hsum_R : ∀ (R : Fin M → Fin M → Prop) [DecidableRel R],
        (∀ u ∈ (Finset.univ : Finset (Fin M)).powersetCard j, cardKey R u ∈ Keys) →
        (((Finset.univ : Finset (Fin M)).powersetCard j).filter
          (fun u => liftKey hb ht (cardKey R u) = Target)).card =
          ∑ K ∈ Keys.filter (fun K => liftKey hb ht K = Target), keyCount R j K := by
      intro R _ hKeys
      have hpart : (((Finset.univ : Finset (Fin M)).powersetCard j).filter
            (fun u => liftKey hb ht (cardKey R u) = Target)).card =
          ∑ K ∈ Keys.filter (fun K => liftKey hb ht K = Target),
            (((Finset.univ : Finset (Fin M)).powersetCard j).filter
              (fun u => cardKey R u = K)).card := by
        rw [← Finset.card_biUnion]
        · congr 1
          ext u
          simp only [Finset.mem_filter, Finset.mem_biUnion]
          constructor
          · rintro ⟨hu, hlift⟩
            exact ⟨cardKey R u, ⟨hKeys u hu, hlift⟩, hu, rfl⟩
          · rintro ⟨K, ⟨_, hlift⟩, hu, rfl⟩
            exact ⟨hu, hlift⟩
        · intro K₁ _ K₂ _ hne
          change Disjoint _ _
          rw [Finset.disjoint_left]
          intro u h1 h2
          exact hne ((Finset.mem_filter.mp h1).2.symm.trans (Finset.mem_filter.mp h2).2)
      exact hpart
    rw [hsum_R R₁ (fun u hu => Finset.mem_union_left _ (Finset.mem_image_of_mem _ hu)),
        hsum_R R₂ (fun u hu => Finset.mem_union_right _ (Finset.mem_image_of_mem _ hu))]
    apply Finset.sum_congr rfl
    intro K _
    exact h j hj K
  · rfl

/-- Adjoining global bottom and top bounds preserves directed `k`-deck equality whenever
the two interiors match on every `j`-deck for `j <= k`. -/
theorem sameDeck_addBounds {M k : ℕ} (R₁ R₂ : Fin M → Fin M → Prop)
    [DecidableRel R₁] [DecidableRel R₂]
    (h : ∀ j ≤ k, ∀ K, keyCount R₁ j K = keyCount R₂ j K) :
    SameDeck (addBoundsRel R₁) (addBoundsRel R₂) k :=
  sameDeck_of_keyCounts _ _ (keyCount_addBounds_eq R₁ R₂ h)

private theorem cycle_keyCount_lt (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j < 2 * m)
    (K : List (List Bool)) :
    keyCount (cycleSinglePoset m).before j K = keyCount (cycleSplitPoset m).before j K := by
  change keyCount (addBoundsRel (cycleInterior m (finRotate (2 * m)))) j K =
    keyCount (addBoundsRel (cycleInterior m (doubledRotation m))) j K
  apply keyCount_addBounds_eq
  intro t ht K'
  obtain ⟨e1⟩ := cycleSingle_iso_altCycle m hm
  obtain ⟨e2⟩ := cycleSplit_iso_altCycleDisj m hm
  have heq : keyCount (altCycleRel (2 * m)) t K' = keyCount (altCycleDisjRel m) t K' := by
    apply keyCount_eq_of_connected_eq (altCycleRel (2 * m)) (altCycleDisjRel m) (2 * m) _ t (by omega) K'
    intro r hr1 hrlt M _ hMconn
    exact (altCycleDisjRel_connected_keyCount hm hr1 hrlt M hMconn).symm
  rw [keyCount_congr e1, keyCount_congr e2]
  exact heq

/-- Exact all-`m` directed induced `j`-deck equality between `cycleSinglePoset m` and
`cycleSplitPoset m` for every `m >= 2` and every `j < 2 * m`. -/
theorem cycle_sameDeck_lt (m : ℕ) (hm : 2 ≤ m) (j : ℕ) (hj : j < 2 * m) :
    SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before j := by
  apply sameDeck_addBounds
  intro t ht K
  obtain ⟨e1⟩ := cycleSingle_iso_altCycle m hm
  obtain ⟨e2⟩ := cycleSplit_iso_altCycleDisj m hm
  have heq : keyCount (altCycleRel (2 * m)) t K = keyCount (altCycleDisjRel m) t K := by
    apply keyCount_eq_of_connected_eq (altCycleRel (2 * m)) (altCycleDisjRel m) (2 * m) _ t (by omega) K
    intro r hr1 hrlt M _ hMconn
    exact (altCycleDisjRel_connected_keyCount hm hr1 hrlt M hMconn).symm
  rw [keyCount_congr e1, keyCount_congr e2]
  exact heq

/-! ## Section 5: Exact Separation at `j = 2 * m`, Lucas Antichain Polynomials, and `cycle_frontier` -/

/-! ### Combinatorial trace interpretation of `lucasTransferMatrix` -/

/-- Antichain generating polynomial of any finite relation `r` on `Fin n` over `Polynomial ℤ`. -/
noncomputable def antichainPoly {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] : Polynomial ℤ :=
  ∑ j ∈ Finset.range (n + 1), (antichainHistogram r j : Polynomial ℤ) * Polynomial.X ^ j

private theorem matrix_pow_apply_eq_sum_walks {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) :
    ∀ (k : ℕ) (i j : Fin 2),
      (A ^ (k + 1)) i j =
        ∑ w : Fin k → Fin 2,
          let f : Fin (k + 2) → Fin 2 := Fin.cons i (Fin.snoc w j)
          ∏ t : Fin (k + 1), A (f t.castSucc) (f t.succ)
  | 0, i, j => by
    have huniq : (Finset.univ : Finset (Fin 0 → Fin 2)) = {Fin.elim0} := by
      ext w; simp [funext_iff]
    rw [huniq, Finset.sum_singleton, Fin.prod_univ_one]
    rw [show A ^ (0 + 1) = A from pow_one A]
    change A i j = A (Fin.cons (α := fun _ => Fin 2) i (Fin.snoc Fin.elim0 j) 0)
      (Fin.cons (α := fun _ => Fin 2) i (Fin.snoc Fin.elim0 j) (Fin.succ 0))
    rw [Fin.cons_zero, Fin.cons_succ]
    change A i j = A i (Fin.snoc (α := fun _ => Fin 2) Fin.elim0 j (Fin.last 0))
    rw [Fin.snoc_last]
  | k + 1, i, j => by
    rw [pow_succ, Matrix.mul_apply]
    simp_rw [matrix_pow_apply_eq_sum_walks A k i]
    simp_rw [Finset.sum_mul]
    let splitEquiv : (Fin (k + 1) → Fin 2) ≃ (Fin k → Fin 2) × Fin 2 :=
      { toFun := fun w => (fun t => w t.castSucc, w (Fin.last k))
        invFun := fun p => Fin.snoc p.1 p.2
        left_inv := fun w => by
          funext t
          refine Fin.lastCases ?_ ?_ t
          · simp
          · intro r; simp
        right_inv := fun p => by
          apply Prod.ext
          · funext r; simp
          · simp }
    rw [← Equiv.sum_comp splitEquiv.symm, Fintype.sum_prod_type_right]
    apply Finset.sum_congr rfl
    intro mid _
    apply Finset.sum_congr rfl
    intro w _
    dsimp only [splitEquiv, Equiv.coe_fn_symm_mk]
    symm
    rw [Fin.prod_univ_castSucc]
    symm
    congr 1
    · apply Finset.prod_congr rfl
      intro t _
      have h1 : (Fin.cons (α := fun _ => Fin 2) i (Fin.snoc (Fin.snoc w mid) j) t.castSucc.castSucc) =
          Fin.cons (α := fun _ => Fin 2) i (Fin.snoc w mid) t.castSucc := by
        refine Fin.cases ?_ ?_ t
        · simp
        · intro r; simp
      have h2 : (Fin.cons (α := fun _ => Fin 2) i (Fin.snoc (Fin.snoc w mid) j) t.castSucc.succ) =
          Fin.cons (α := fun _ => Fin 2) i (Fin.snoc w mid) t.succ := by
        refine Fin.lastCases ?_ ?_ t
        · simp
        · intro r; simp
      rw [h1, h2]
    · have hidx : (Fin.last (k + 1)).castSucc = (Fin.last k).castSucc.succ := Fin.ext rfl
      rw [hidx, Fin.cons_succ, Fin.snoc_castSucc, Fin.snoc_last, Fin.cons_succ, Fin.snoc_last]

private theorem matrix_trace_pow_eq_sum_cycles {R : Type*} [CommRing R]
    (A : Matrix (Fin 2) (Fin 2) R) (n : ℕ) (hn : 1 ≤ n) :
    (A ^ n).trace =
      ∑ w : Fin n → Fin 2, ∏ t : Fin n, A (w t) (w ⟨(t.val + 1) % n, Nat.mod_lt _ hn⟩) := by
  obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  simp only [Matrix.trace, Matrix.diag_apply]
  simp_rw [matrix_pow_apply_eq_sum_walks A k]
  let consEquiv : (Fin (k + 1) → Fin 2) ≃ Fin 2 × (Fin k → Fin 2) :=
    { toFun := fun w => (w 0, fun r => w r.succ)
      invFun := fun p => Fin.cons p.1 p.2
      left_inv := fun w => by
        funext t
        refine Fin.cases ?_ ?_ t <;> simp
      right_inv := fun p => by
        apply Prod.ext
        · simp
        · funext r; simp }
  rw [← Equiv.sum_comp consEquiv.symm, Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro w _
  dsimp only [consEquiv, Equiv.coe_fn_symm_mk]
  apply Finset.prod_congr rfl
  intro t _
  have h1 : Fin.cons (α := fun _ => Fin 2) i (Fin.snoc w i) t.castSucc =
      Fin.cons (α := fun _ => Fin 2) i w t := by
    refine Fin.cases ?_ ?_ t <;> simp
  have h2 : Fin.cons (α := fun _ => Fin 2) i (Fin.snoc w i) t.succ =
      Fin.cons (α := fun _ => Fin 2) i w ⟨(t.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ := by
    refine Fin.lastCases ?_ ?_ t
    · simp [Nat.mod_self]
    · intro r
      have hmod : (r.val + 1) % (k + 1) = r.val + 1 := Nat.mod_eq_of_lt (by omega)
      have hidx : (⟨(r.val + 1) % (k + 1), Nat.mod_lt _ (by omega)⟩ : Fin (k + 1)) = r.succ :=
        Fin.ext (by dsimp; exact hmod)
      simp [hidx]
  rw [h1, h2]

/-- Exact combinatorial identification of the `2 * L`-th trace of `lucasTransferMatrix X`
with the antichain generating polynomial of the alternating `2 * L`-cycle `altCycleRel L`. -/
theorem lucas_trace_eq_antichainPoly (L : ℕ) (hL : 2 ≤ L) :
    ((lucasTransferMatrix (Polynomial.X : Polynomial ℤ)) ^ (2 * L)).trace =
      antichainPoly (altCycleRel L) := by
  rw [matrix_trace_pow_eq_sum_cycles _ (2 * L) (by omega)]
  let nextFin : Fin (2 * L) ≃ Fin (2 * L) := finRotate (2 * L)
  have hnext_val : ∀ t : Fin (2 * L), (nextFin t).val = (t.val + 1) % (2 * L) :=
    fun t => finRotate_val (by omega) t
  have hnext_eq : ∀ t : Fin (2 * L),
      (⟨(t.val + 1) % (2 * L), Nat.mod_lt _ (by omega)⟩ : Fin (2 * L)) = nextFin t :=
    fun t => Fin.ext (hnext_val t).symm
  simp_rw [hnext_eq]
  let indEquiv : Finset (Fin (2 * L)) ≃ (Fin (2 * L) → Fin 2) :=
    { toFun := fun s t => if t ∈ s then 1 else 0
      invFun := fun w => Finset.univ.filter fun t => w t = 1
      left_inv := fun s => by ext t; simp
      right_inv := fun w => by
        funext t
        match hw : w t with
        | 0 => simp [hw]
        | 1 => simp [hw] }
  rw [← Equiv.sum_comp indEquiv]
  have hterm : ∀ s : Finset (Fin (2 * L)),
      (∏ t : Fin (2 * L),
        lucasTransferMatrix (Polynomial.X : Polynomial ℤ) (indEquiv s t) (indEquiv s (nextFin t))) =
      if DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
          (altCycleRel L) s then
        (Polynomial.X : Polynomial ℤ) ^ s.card
      else 0 := by
    intro s
    have hanti_iff :
        DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
          (altCycleRel L) s ↔
        ∀ t : Fin (2 * L), ¬ (t ∈ s ∧ nextFin t ∈ s) := by
      unfold DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
      constructor
      · intro h t ⟨ht, hnt⟩
        have hadj : undirEdge (altCycleRel L) t (nextFin t) :=
          (altCycleRel_undir_iff t (nextFin t)).mpr (Or.inl (hnext_val t).symm)
        rcases hadj with h1 | h2
        · exact h t ht (nextFin t) hnt h1
        · exact h (nextFin t) hnt t ht h2
      · intro h a ha b hb hab
        have hadj := (altCycleRel_undir_iff a b).mp (Or.inl hab)
        rcases hadj with h1 | h2
        · have hb_eq : b = nextFin a := Fin.ext ((hnext_val a).trans h1).symm
          exact h a ⟨ha, hb_eq ▸ hb⟩
        · have ha_eq : a = nextFin b := Fin.ext ((hnext_val b).trans h2).symm
          exact h b ⟨hb, ha_eq ▸ ha⟩
    by_cases hA : DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
        (altCycleRel L) s
    · simp only [hA, ↓reduceIte]
      have hno := hanti_iff.mp hA
      have hfac : ∀ t : Fin (2 * L),
          lucasTransferMatrix (Polynomial.X : Polynomial ℤ)
            (indEquiv s t) (indEquiv s (nextFin t)) =
          if nextFin t ∈ s then Polynomial.X else 1 := by
        intro t
        have hnt := hno t
        dsimp only [indEquiv, Equiv.coe_fn_mk]
        by_cases h1 : t ∈ s <;> by_cases h2 : nextFin t ∈ s
        · exact False.elim (hnt ⟨h1, h2⟩)
        · simp [h1, h2, lucasTransferMatrix]
        · simp [h1, h2, lucasTransferMatrix]
        · simp [h1, h2, lucasTransferMatrix]
      simp_rw [hfac]
      rw [Equiv.prod_comp nextFin (fun u => if u ∈ s then (Polynomial.X : Polynomial ℤ) else 1)]
      rw [Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1
      congr 1
      ext u; simp
    · simp only [hA, ↓reduceIte]
      have hex : ∃ t : Fin (2 * L), t ∈ s ∧ nextFin t ∈ s := by
        by_contra hall
        push Not at hall
        exact hA (hanti_iff.mpr fun t ⟨h1, h2⟩ => hall t h1 h2)
      rcases hex with ⟨t₀, ht₀, hnt₀⟩
      apply Finset.prod_eq_zero (Finset.mem_univ t₀)
      simp [indEquiv, ht₀, hnt₀, lucasTransferMatrix]
  simp_rw [hterm]
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  unfold antichainPoly
  let P := (Finset.univ : Finset (Finset (Fin (2 * L)))).filter
    (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain (altCycleRel L))
  have hmaps : ∀ s ∈ P, s.card ∈ Finset.range (2 * L + 1) := by
    intro s _
    rw [Finset.mem_range]
    have hle : s.card ≤ 2 * L := by
      simpa using Finset.card_le_univ s
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro j _
  have hconst : ∑ s ∈ P.filter (fun s => s.card = j), (Polynomial.X : Polynomial ℤ) ^ s.card =
      ∑ _s ∈ P.filter (fun s => s.card = j), (Polynomial.X : Polynomial ℤ) ^ j := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  congr 1
  unfold antichainHistogram
  congr 1
  ext s
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ, and_comm]

private theorem antichainHistogram_addBounds_eq {n : ℕ} (R : Fin n → Fin n → Prop)
    [DecidableRel R] (j : ℕ) :
    antichainHistogram (addBoundsRel R) j =
      antichainHistogram R j + if j = 1 then 2 else 0 := by
  let emb : Fin n → Fin (n + 2) := fun x => ⟨x.val + 1, by omega⟩
  have hemb_inj : Function.Injective emb := fun a b h => by
    have hv := congrArg Fin.val h; dsimp [emb] at hv; exact Fin.ext (by omega)
  have hanti_int : ∀ u : Finset (Fin n),
      DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
        (addBoundsRel R) (u.image emb) ↔
      DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain R u := by
    intro u
    unfold DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
    constructor
    · intro h a ha b hb hRab
      apply h (emb a) (Finset.mem_image_of_mem emb ha) (emb b) (Finset.mem_image_of_mem emb hb)
      exact Or.inr (Or.inr ⟨⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩,
        ⟨by dsimp [emb]; omega, by dsimp [emb]; omega⟩, by simpa [emb] using hRab⟩)
    · intro h x hx y hy hxy
      rcases Finset.mem_image.mp hx with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hy with ⟨b, hb, rfl⟩
      rcases hxy with ⟨h0, _⟩ | ⟨_, htop⟩ | ⟨_, _, hR⟩
      · dsimp [emb] at h0; omega
      · dsimp [emb] at htop; omega
      · exact h a ha b hb (by simpa [emb] using hR)
  have hno_bounds : ∀ s : Finset (Fin (n + 2)), 2 ≤ s.card →
      DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
        (addBoundsRel R) s →
      (0 : Fin (n + 2)) ∉ s ∧ (⟨n + 1, by omega⟩ : Fin (n + 2)) ∉ s := by
    intro s hcard hanti
    constructor
    · intro h0
      have hpos_er : 0 < (s.erase (0 : Fin (n + 2))).card := by
        rw [Finset.card_erase_of_mem h0]; omega
      obtain ⟨x, hxe⟩ := Finset.card_pos.mp hpos_er
      rcases Finset.mem_erase.mp hxe with ⟨hne, hx⟩
      have hpos : 0 < x.val := by
        by_contra hle; exact hne (Fin.ext (by simp only [Fin.val_zero]; omega))
      exact hanti 0 h0 x hx (Or.inl ⟨rfl, hpos⟩)
    · intro htop
      have hpos_er : 0 < (s.erase (⟨n + 1, by omega⟩ : Fin (n + 2))).card := by
        rw [Finset.card_erase_of_mem htop]; omega
      obtain ⟨x, hxe⟩ := Finset.card_pos.mp hpos_er
      rcases Finset.mem_erase.mp hxe with ⟨hne, hx⟩
      have hlt : x.val < n + 1 := by
        have hxlt := x.isLt
        by_contra hge; exact hne (Fin.ext (by dsimp; omega))
      exact hanti x hx ⟨n + 1, by omega⟩ htop (Or.inr (Or.inl ⟨hlt, rfl⟩))
  unfold antichainHistogram
  let IntCards := ((Finset.univ : Finset (Fin n)).powersetCard j).filter
    (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain R)
  by_cases hj1 : j = 1
  · subst hj1
    simp only [↓reduceIte]
    have heq : ((Finset.univ : Finset (Fin (n + 2))).powersetCard 1).filter
        (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
          (addBoundsRel R)) =
        IntCards.image (Finset.image emb) ∪ {{0}, {⟨n + 1, by omega⟩}} := by
      ext s
      simp only [IntCards, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_union, Finset.mem_image, Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hc, hanti⟩
        rcases Finset.card_eq_one.mp hc with ⟨x, rfl⟩
        by_cases hx0 : x.val = 0
        · right; left; have hxeq : x = 0 := Fin.ext hx0; rw [hxeq]
        · by_cases hxt : x.val = n + 1
          · right; right; have hxeq : x = ⟨n + 1, by omega⟩ := Fin.ext hxt; rw [hxeq]
          · left
            have hxlt := x.isLt
            have hx_eq : ({⟨x.val - 1, by omega⟩} : Finset (Fin n)).image emb = {x} := by
              rw [Finset.image_singleton]
              congr 1; exact Fin.ext (by dsimp [emb]; omega)
            refine ⟨{⟨x.val - 1, by omega⟩}, ⟨Finset.card_singleton _, ?_⟩, hx_eq⟩
            exact (hanti_int _).mp (hx_eq.symm ▸ hanti)
      · rintro (⟨u, ⟨hu1, huA⟩, rfl⟩ | rfl | rfl)
        · exact ⟨by rw [Finset.card_image_of_injective _ hemb_inj, hu1], (hanti_int u).mpr huA⟩
        · refine ⟨Finset.card_singleton _, fun a ha b hb hab => ?_⟩
          rw [Finset.mem_singleton] at ha hb; subst ha; subst hb
          have h0 : (0 : Fin (n + 2)).val = 0 := rfl
          rcases hab with ⟨_, h⟩ | ⟨_, h⟩ | ⟨⟨h, _⟩, _, _⟩ <;> omega
        · refine ⟨Finset.card_singleton _, fun a ha b hb hab => ?_⟩
          rw [Finset.mem_singleton] at ha hb; subst ha; subst hb
          have ht : (⟨n + 1, by omega⟩ : Fin (n + 2)).val = n + 1 := rfl
          rcases hab with ⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩ <;> omega
    have hdisj : Disjoint (IntCards.image (Finset.image emb))
        ({{0}, {⟨n + 1, by omega⟩}} : Finset (Finset (Fin (n + 2)))) := by
      rw [Finset.disjoint_left]
      intro s h1 h2
      rcases Finset.mem_image.mp h1 with ⟨u, _, rfl⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at h2
      rcases h2 with h0 | ht
      · have hmem : (0 : Fin (n + 2)) ∈ u.image emb := by rw [h0]; simp
        rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        have hv := congrArg Fin.val ha; simp only [Fin.val_zero, emb] at hv; omega
      · have hmem : (⟨n + 1, by omega⟩ : Fin (n + 2)) ∈ u.image emb := by rw [ht]; simp
        rcases Finset.mem_image.mp hmem with ⟨a, _, ha⟩
        have hv := congrArg Fin.val ha; dsimp [emb] at hv; omega
    have hpair_ne : ({0} : Finset (Fin (n + 2))) ≠ {⟨n + 1, by omega⟩} := by
      intro h
      have hmem : (0 : Fin (n + 2)) ∈ ({⟨n + 1, by omega⟩} : Finset (Fin (n + 2))) := by
        rw [← h]; simp
      rw [Finset.mem_singleton] at hmem
      have hv := congrArg Fin.val hmem; simp only [Fin.val_zero] at hv; omega
    rw [heq, Finset.card_union_of_disjoint hdisj,
      Finset.card_image_of_injective _ (Finset.image_injective hemb_inj),
      Finset.card_pair hpair_ne]
  · simp only [hj1, ↓reduceIte, add_zero]
    have heq : ((Finset.univ : Finset (Fin (n + 2))).powersetCard j).filter
        (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
          (addBoundsRel R)) =
        IntCards.image (Finset.image emb) := by
      ext s
      simp only [IntCards, Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ,
        true_and, Finset.mem_image]
      constructor
      · rintro ⟨hc, hanti⟩
        by_cases hj0 : j = 0
        · subst hj0
          have hs0 : s = ∅ := Finset.card_eq_zero.mp hc
          subst hs0
          refine ⟨∅, ⟨Finset.card_empty, fun a ha => False.elim (Finset.notMem_empty a ha)⟩,
            Finset.image_empty _⟩
        · have hge2 : 2 ≤ s.card := by omega
          have ⟨h0not, htnot⟩ := hno_bounds s hge2 hanti
          let u : Finset (Fin n) := Finset.univ.filter (fun x => emb x ∈ s)
          have hu_img : u.image emb = s := by
            ext y
            simp only [u, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
            constructor
            · rintro ⟨x, hx, rfl⟩; exact hx
            · intro hy
              have hy0 : y.val ≠ 0 := fun h => h0not ((Fin.ext h : y = 0) ▸ hy)
              have hyt : y.val ≠ n + 1 := fun h => htnot ((Fin.ext h : y = ⟨n + 1, by omega⟩) ▸ hy)
              have hylt := y.isLt
              have hye : emb ⟨y.val - 1, by omega⟩ = y := Fin.ext (by dsimp [emb]; omega)
              exact ⟨⟨y.val - 1, by omega⟩, hye.symm ▸ hy, hye⟩
          refine ⟨u, ⟨?_, (hanti_int u).mp (hu_img.symm ▸ hanti)⟩, hu_img⟩
          rw [← Finset.card_image_of_injective u hemb_inj, hu_img, hc]
      · rintro ⟨u, ⟨huc, huA⟩, rfl⟩
        exact ⟨by rw [Finset.card_image_of_injective _ hemb_inj, huc], (hanti_int u).mpr huA⟩
    rw [heq, Finset.card_image_of_injective _ (Finset.image_injective hemb_inj)]

private theorem antichainPoly_congr {n₁ n₂ : ℕ}
    {r : Fin n₁ → Fin n₁ → Prop} {s : Fin n₂ → Fin n₂ → Prop}
    [DecidableRel r] [DecidableRel s] (e : r ≃r s) :
    antichainPoly r = antichainPoly s := by
  have hn : n₁ = n₂ := by
    have := Fintype.card_congr e.toEquiv
    simpa using this
  subst hn
  unfold antichainPoly
  apply Finset.sum_congr rfl
  intro j _
  rw [antichainHistogram_congr e j]

private theorem antichainPoly_coeff {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (j : ℕ) :
    (antichainPoly r).coeff j = (antichainHistogram r j : ℤ) := by
  unfold antichainPoly
  have hsum : ∀ (S : Finset ℕ) (f : ℕ → Polynomial ℤ),
      (∑ k ∈ S, f k).coeff j = ∑ k ∈ S, (f k).coeff j := by
    intro S f
    induction S using Finset.cons_induction with
    | empty => simp
    | cons a s ha ih => rw [Finset.sum_cons, Finset.sum_cons, Polynomial.coeff_add, ih]
  rw [hsum]
  have hterm : ∀ k ∈ Finset.range (n + 1),
      ((antichainHistogram r k : Polynomial ℤ) * Polynomial.X ^ k).coeff j =
        if j = k then (antichainHistogram r k : ℤ) else 0 := by
    intro k _
    have hC : (antichainHistogram r k : Polynomial ℤ) = Polynomial.C (antichainHistogram r k : ℤ) :=
      (map_natCast (Polynomial.C : ℤ →+* Polynomial ℤ) (antichainHistogram r k)).symm
    rw [hC, Polynomial.coeff_C_mul_X_pow]
  rw [Finset.sum_congr rfl hterm]
  by_cases hj : j < n + 1
  · rw [Finset.sum_eq_single j]
    · exact ite_eq_left_iff.mpr fun h => False.elim (h rfl)
    · intro k _ hkj; exact ite_eq_right_iff.mpr fun h => False.elim (hkj h.symm)
    · intro hnot; exact False.elim (hnot (Finset.mem_range.mpr hj))
  · rw [Finset.sum_eq_zero]
    · have hgt : Fintype.card (Fin n) < j := by simp; omega
      rw [antichainHistogram_above r hgt, Nat.cast_zero]
    · intro k hk
      rw [Finset.mem_range] at hk
      exact ite_eq_right_iff.mpr fun h => by omega

private theorem antichainPoly_addBounds {n : ℕ} (R : Fin n → Fin n → Prop) [DecidableRel R] :
    antichainPoly (addBoundsRel R) = antichainPoly R + 2 * Polynomial.X := by
  ext j
  have h2C : (2 : Polynomial ℤ) * Polynomial.X = Polynomial.C (2 : ℤ) * Polynomial.X := by simp
  rw [Polynomial.coeff_add, antichainPoly_coeff, antichainPoly_coeff,
    antichainHistogram_addBounds_eq, h2C, Polynomial.coeff_C_mul, Polynomial.coeff_X]
  by_cases hj : j = 1
  · subst hj
    rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl),
      ite_eq_left_iff.mpr fun h => False.elim (h rfl), Nat.cast_add, Nat.cast_ofNat]
    ring
  · rw [ite_eq_right_iff.mpr fun h => False.elim (hj h),
      ite_eq_right_iff.mpr fun h => False.elim (hj h.symm), add_zero]
    ring

private theorem antichainPoly_eq_sum_powerset {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] :
    antichainPoly r =
      ∑ s ∈ (Finset.univ : Finset (Finset (Fin n))).filter
        (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain r),
        (Polynomial.X : Polynomial ℤ) ^ s.card := by
  unfold antichainPoly
  let P := (Finset.univ : Finset (Finset (Fin n))).filter
    (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain r)
  have hmaps : ∀ s ∈ P, s.card ∈ Finset.range (n + 1) := by
    intro s _
    rw [Finset.mem_range]
    have hle : s.card ≤ n := by simpa using Finset.card_le_univ s
    omega
  rw [← Finset.sum_fiberwise_of_maps_to hmaps]
  apply Finset.sum_congr rfl
  intro j _
  have hconst : ∑ s ∈ P.filter (fun s => s.card = j), (Polynomial.X : Polynomial ℤ) ^ s.card =
      ∑ _s ∈ P.filter (fun s => s.card = j), (Polynomial.X : Polynomial ℤ) ^ j := by
    apply Finset.sum_congr rfl
    intro s hs
    rw [(Finset.mem_filter.mp hs).2]
  rw [hconst, Finset.sum_const, nsmul_eq_mul]
  congr 1
  congr 1
  unfold antichainHistogram
  congr 1
  ext s
  simp only [P, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_powersetCard,
    Finset.subset_univ, and_comm]

private theorem antichainPoly_altCycleDisj (m : ℕ) :
    antichainPoly (altCycleDisjRel m) = (antichainPoly (altCycleRel m)) ^ 2 := by
  rw [antichainPoly_eq_sum_powerset, antichainPoly_eq_sum_powerset, sq, Finset.sum_mul_sum]
  let embL : Fin (2 * m) → Fin (4 * m) := fun x => ⟨x.val, by omega⟩
  let embR : Fin (2 * m) → Fin (4 * m) := fun x => ⟨2 * m + x.val, by omega⟩
  have hinjL : Function.Injective embL := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin (4 * m) → ℕ) h)
  have hinjR : Function.Injective embR := fun a b h => by
    have hv := congrArg (Fin.val : Fin (4 * m) → ℕ) h; dsimp [embR] at hv; exact Fin.ext (by omega)
  have hdisj_img : ∀ u v : Finset (Fin (2 * m)), Disjoint (u.image embL) (v.image embR) := by
    intro u v
    rw [Finset.disjoint_left]
    intro x h1 h2
    rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
    have hv := congrArg Fin.val hb; dsimp [embL, embR] at hv; omega
  let P2 := (Finset.univ : Finset (Finset (Fin (2 * m)))).filter
    (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain (altCycleRel m))
  let P4 := (Finset.univ : Finset (Finset (Fin (4 * m)))).filter
    (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain (altCycleDisjRel m))
  rw [← Finset.sum_product']
  change ∑ s ∈ P4, (Polynomial.X : Polynomial ℤ) ^ s.card =
    ∑ p ∈ P2 ×ˢ P2, (Polynomial.X : Polynomial ℤ) ^ p.1.card * Polynomial.X ^ p.2.card
  symm
  refine Finset.sum_bij (fun p _ => p.1.image embL ∪ p.2.image embR) ?_ ?_ ?_ ?_
  · rintro ⟨u, v⟩ hp
    simp only [P2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and] at hp
    simp only [P4, Finset.mem_filter, Finset.mem_univ, true_and]
    intro x hx y hy hxy
    rcases Finset.mem_union.mp hx with hxL | hxR <;> rcases Finset.mem_union.mp hy with hyL | hyR
    · rcases Finset.mem_image.mp hxL with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hyL with ⟨b, hb, rfl⟩
      rcases hxy with ⟨_, _, h⟩ | ⟨hge, _, _⟩
      · exact hp.1 a ha b hb h
      · dsimp [embL] at hge; omega
    · rcases Finset.mem_image.mp hxL with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hyR with ⟨b, _, rfl⟩
      have ha : (embL a).val = a.val := rfl
      have hb : (embR b).val = 2 * m + b.val := rfl
      have halt := a.isLt
      rcases hxy with ⟨_, hlt, _⟩ | ⟨hge, _, _⟩ <;> omega
    · rcases Finset.mem_image.mp hxR with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp hyL with ⟨b, _, rfl⟩
      have ha : (embR a).val = 2 * m + a.val := rfl
      have hb : (embL b).val = b.val := rfl
      have hblt := b.isLt
      rcases hxy with ⟨hlt, _, _⟩ | ⟨_, hge, _⟩ <;> omega
    · rcases Finset.mem_image.mp hxR with ⟨a, ha, rfl⟩
      rcases Finset.mem_image.mp hyR with ⟨b, hb, rfl⟩
      rcases hxy with ⟨hlt, _, _⟩ | ⟨_, _, h⟩
      · dsimp [embR] at hlt; omega
      · have h' : altCycleRel m a b := by
          convert h using 1 <;> (apply Fin.ext; dsimp [embR]; omega)
        exact hp.2 a ha b hb h'
  · rintro ⟨u₁, v₁⟩ _ ⟨u₂, v₂⟩ _ heq
    have hL : u₁ = u₂ := by
      ext a
      have hm : embL a ∈ u₁.image embL ∪ v₁.image embR ↔
          embL a ∈ u₂.image embL ∪ v₂.image embR := by rw [heq]
      have hnot : ∀ v : Finset (Fin (2 * m)), embL a ∉ v.image embR := fun v hv => by
        rcases Finset.mem_image.mp hv with ⟨b, _, hb⟩
        have := congrArg Fin.val hb; dsimp [embL, embR] at this; omega
      simp only [Finset.mem_union, hnot, or_false, Finset.mem_image, hinjL.eq_iff, exists_eq_right] at hm
      exact hm
    have hR : v₁ = v₂ := by
      ext b
      have hm : embR b ∈ u₁.image embL ∪ v₁.image embR ↔
          embR b ∈ u₂.image embL ∪ v₂.image embR := by rw [heq]
      have hnot : ∀ u : Finset (Fin (2 * m)), embR b ∉ u.image embL := fun u hu => by
        rcases Finset.mem_image.mp hu with ⟨a, _, ha⟩
        have := congrArg Fin.val ha; dsimp [embL, embR] at this; omega
      simp only [Finset.mem_union, hnot, false_or, Finset.mem_image, hinjR.eq_iff, exists_eq_right] at hm
      exact hm
    exact Prod.ext hL hR
  · intro s hs
    simp only [P4, Finset.mem_filter, Finset.mem_univ, true_and] at hs
    let u : Finset (Fin (2 * m)) := Finset.univ.filter (fun a => embL a ∈ s)
    let v : Finset (Fin (2 * m)) := Finset.univ.filter (fun b => embR b ∈ s)
    refine ⟨(u, v), ?_, ?_⟩
    · simp only [P2, Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro a ha b hb hab
        exact hs (embL a) (Finset.mem_filter.mp ha).2 (embL b) (Finset.mem_filter.mp hb).2
          (Or.inl ⟨a.isLt, b.isLt, hab⟩)
      · intro a ha b hb hab
        refine hs (embR a) (Finset.mem_filter.mp ha).2 (embR b) (Finset.mem_filter.mp hb).2
          (Or.inr ⟨by dsimp [embR]; omega, by dsimp [embR]; omega, ?_⟩)
        convert hab using 1 <;> (apply Fin.ext; dsimp [embR]; omega)
    · ext x
      simp only [u, v, Finset.mem_union, Finset.mem_image, Finset.mem_filter, Finset.mem_univ,
        true_and]
      constructor
      · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
      · intro hx
        by_cases hlt : x.val < 2 * m
        · left; exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
        · right
          have hxe : embR ⟨x.val - 2 * m, by omega⟩ = x := Fin.ext (by dsimp [embR]; omega)
          exact ⟨⟨x.val - 2 * m, by omega⟩, hxe.symm ▸ hx, hxe⟩
  · rintro ⟨u, v⟩ _
    rw [Finset.card_union_of_disjoint (hdisj_img u v),
      Finset.card_image_of_injective _ hinjL,
      Finset.card_image_of_injective _ hinjR, pow_add]

/-- Exact antichain generating polynomial difference between `cycleSplitPoset m` and
`cycleSinglePoset m` over `Polynomial ℤ`, derived directly from the Lucas transfer-matrix
identity. Note that this identity lives in `Polynomial ℤ`; under evaluation into any
commutative ring of characteristic `2`, the leading factor `2` makes the difference vanish. -/
theorem cycle_antichain_poly_difference (m : ℕ) (hm : 2 ≤ m) :
    antichainPoly (cycleSplitPoset m).before - antichainPoly (cycleSinglePoset m).before =
      2 * (Polynomial.X : Polynomial ℤ) ^ (2 * m) := by
  obtain ⟨e1⟩ := cycleSingle_iso_altCycle m hm
  obtain ⟨e2⟩ := cycleSplit_iso_altCycleDisj m hm
  change antichainPoly (addBoundsRel (cycleInterior m (doubledRotation m))) -
    antichainPoly (addBoundsRel (cycleInterior m (finRotate (2 * m)))) = _
  rw [antichainPoly_addBounds, antichainPoly_addBounds,
    antichainPoly_congr e2, antichainPoly_congr e1,
    antichainPoly_altCycleDisj,
    ← lucas_trace_eq_antichainPoly m hm,
    ← lucas_trace_eq_antichainPoly (2 * m) (by omega),
    show 2 * (2 * m) = 4 * m by omega]
  have hid := lucas_transfer_trace_identity (Polynomial.X : Polynomial ℤ) m
  linear_combination hid

/-! ### Three-variable combinatorial trace interpretation of `bipartiteTransferMatrix` -/

private def bipartiteCycleRel (L : ℕ) (a b : Fin (2 * L)) : Prop :=
  ∃ (_ : a.val < L) (_ : L ≤ b.val),
    b.val - L = a.val ∨ b.val - L = (a.val + 1) % L

private instance bipartiteCycleRel_decidable (L : ℕ) : DecidableRel (bipartiteCycleRel L) := by
  intro a b; unfold bipartiteCycleRel; infer_instance

/-- Three-variable induced-subgraph enumerator of a single alternating `2 * L`-cycle over any
commutative ring `R`, weighting each subset `S ⊆ Fin (2 * L)` by `x_b` per lower vertex
(`v < L`), `x_t` per upper vertex (`L <= v`), and `y` per induced directed edge. -/
def bipartiteCycleSum {R : Type*} [CommRing R] (L : ℕ) (x_b x_t y : R) : R :=
  ∑ S : Finset (Fin (2 * L)),
    x_b ^ (S.filter fun v => v.val < L).card *
    x_t ^ (S.filter fun v => L ≤ v.val).card *
    y ^ ((S ×ˢ S).filter fun p => bipartiteCycleRel L p.1 p.2).card

/-- Three-variable induced-subgraph enumerator of `cycleInterior m σ` on `Fin (4 * m)` over any
commutative ring `R`, weighting each subset `S ⊆ Fin (4 * m)` by `x_b` per lower vertex
(`v < 2 * m`), `x_t` per upper vertex (`2 * m <= v`), and `y` per induced directed edge. -/
def bipartiteSubgraphSum {R : Type*} [CommRing R] {m : ℕ}
    (σ : Equiv.Perm (Fin (2 * m))) (x_b x_t y : R) : R :=
  ∑ S : Finset (Fin (4 * m)),
    x_b ^ (S.filter fun v => v.val < 2 * m).card *
    x_t ^ (S.filter fun v => 2 * m ≤ v.val).card *
    y ^ ((S ×ˢ S).filter fun p => cycleInterior m σ p.1 p.2).card

/-- Exact three-variable combinatorial identification of `((bipartiteTransferMatrix x_b x_t y) ^ L).trace`
with the subset enumerator `bipartiteCycleSum L x_b x_t y` weighted by lower vertices, upper
vertices, and induced edges of the alternating `2 * L`-cycle, over any commutative ring `R`. -/
theorem bipartite_trace_eq_bipartiteCycleSum {R : Type*} [CommRing R]
    (L : ℕ) (hL : 2 ≤ L) (x_b x_t y : R) :
    ((bipartiteTransferMatrix x_b x_t y) ^ L).trace = bipartiteCycleSum L x_b x_t y := by
  rw [matrix_trace_pow_eq_sum_cycles _ L (by omega)]
  let nextFin : Fin L ≃ Fin L := finRotate L
  have hnext_val : ∀ t : Fin L, (nextFin t).val = (t.val + 1) % L :=
    fun t => finRotate_val hL t
  have hnext_eq : ∀ t : Fin L,
      (⟨(t.val + 1) % L, Nat.mod_lt _ (by omega)⟩ : Fin L) = nextFin t :=
    fun t => Fin.ext (hnext_val t).symm
  simp_rw [hnext_eq]
  let indEquiv : Finset (Fin L) ≃ (Fin L → Fin 2) :=
    { toFun := fun s t => if t ∈ s then 1 else 0
      invFun := fun w => Finset.univ.filter fun t => w t = 1
      left_inv := fun s => by ext t; simp
      right_inv := fun w => by
        funext t
        match hw : w t with
        | 0 => simp [hw]
        | 1 => simp [hw] }
  rw [← Equiv.sum_comp indEquiv]
  have hrow : ∀ S_hi : Finset (Fin L),
      (∏ t : Fin L,
        bipartiteTransferMatrix x_b x_t y (indEquiv S_hi t) (indEquiv S_hi (nextFin t))) =
      ∑ S_lo : Finset (Fin L),
        x_b ^ S_lo.card * x_t ^ S_hi.card *
          y ^ (∑ t ∈ S_lo, ((if t ∈ S_hi then 1 else 0) + (if nextFin t ∈ S_hi then 1 else 0))) := by
    intro S_hi
    let deg : Fin L → ℕ := fun t =>
      (if t ∈ S_hi then 1 else 0) + (if nextFin t ∈ S_hi then 1 else 0)
    have hfac : ∀ t : Fin L,
        bipartiteTransferMatrix x_b x_t y (indEquiv S_hi t) (indEquiv S_hi (nextFin t)) =
        (if nextFin t ∈ S_hi then x_t else 1) * (x_b * y ^ deg t + 1) := by
      intro t
      dsimp only [indEquiv, Equiv.coe_fn_mk, deg]
      by_cases h1 : t ∈ S_hi <;> by_cases h2 : nextFin t ∈ S_hi
      · simp [h1, h2, bipartiteTransferMatrix]; ring
      · simp [h1, h2, bipartiteTransferMatrix]; ring
      · simp [h1, h2, bipartiteTransferMatrix]; ring
      · simp [h1, h2, bipartiteTransferMatrix]; ring
    simp_rw [hfac]
    rw [Finset.prod_mul_distrib]
    have htop : (∏ t : Fin L, if nextFin t ∈ S_hi then x_t else 1) = x_t ^ S_hi.card := by
      rw [Equiv.prod_comp nextFin (fun u => if u ∈ S_hi then x_t else 1),
        Finset.prod_ite, Finset.prod_const_one, mul_one, Finset.prod_const]
      congr 1; congr 1; ext u; simp
    have hbot : (∏ t : Fin L, (x_b * y ^ deg t + 1)) =
        ∑ S_lo : Finset (Fin L), x_b ^ S_lo.card * y ^ (∑ t ∈ S_lo, deg t) := by
      rw [Finset.prod_add, Finset.powerset_univ]
      apply Finset.sum_congr rfl
      intro S_lo _
      rw [Finset.prod_const_one, mul_one, Finset.prod_mul_distrib, Finset.prod_const,
        Finset.prod_pow_eq_pow_sum]
    rw [htop, hbot, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro S_lo _
    dsimp only [deg]
    ring
  simp_rw [hrow]
  rw [← Fintype.sum_prod_type']
  unfold bipartiteCycleSum
  let embLo : Fin L → Fin (2 * L) := fun i => ⟨i.val, by omega⟩
  let embHi : Fin L → Fin (2 * L) := fun i => ⟨L + i.val, by omega⟩
  have hinjLo : Function.Injective embLo := fun a b h =>
    Fin.ext (congrArg (Fin.val : Fin (2 * L) → ℕ) h)
  have hinjHi : Function.Injective embHi := fun a b h => by
    have hv := congrArg (Fin.val : Fin (2 * L) → ℕ) h; dsimp [embHi] at hv; exact Fin.ext (by omega)
  refine Finset.sum_bij (fun p _ => p.2.image embLo ∪ p.1.image embHi) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨H₁, L₁⟩ _ ⟨H₂, L₂⟩ _ heq
    have hL_eq : L₁ = L₂ := by
      ext i
      have hm : embLo i ∈ L₁.image embLo ∪ H₁.image embHi ↔
          embLo i ∈ L₂.image embLo ∪ H₂.image embHi := by rw [heq]
      have hnot : ∀ H : Finset (Fin L), embLo i ∉ H.image embHi := fun H hH => by
        rcases Finset.mem_image.mp hH with ⟨j, _, hj⟩
        have hv := congrArg Fin.val hj; dsimp [embLo, embHi] at hv; omega
      simp only [Finset.mem_union, hnot, or_false, Finset.mem_image, hinjLo.eq_iff,
        exists_eq_right] at hm
      exact hm
    have hH_eq : H₁ = H₂ := by
      ext j
      have hm : embHi j ∈ L₁.image embLo ∪ H₁.image embHi ↔
          embHi j ∈ L₂.image embLo ∪ H₂.image embHi := by rw [heq]
      have hnot : ∀ S : Finset (Fin L), embHi j ∉ S.image embLo := fun S hS => by
        rcases Finset.mem_image.mp hS with ⟨i, _, hi⟩
        have hv := congrArg Fin.val hi; dsimp [embLo, embHi] at hv; omega
      simp only [Finset.mem_union, hnot, false_or, Finset.mem_image, hinjHi.eq_iff,
        exists_eq_right] at hm
      exact hm
    exact Prod.ext hH_eq hL_eq
  · intro S _
    let S_lo : Finset (Fin L) := Finset.univ.filter fun i => embLo i ∈ S
    let S_hi : Finset (Fin L) := Finset.univ.filter fun j => embHi j ∈ S
    refine ⟨(S_hi, S_lo), Finset.mem_univ _, ?_⟩
    ext v
    simp only [S_lo, S_hi, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨i, hi, rfl⟩ | ⟨j, hj, rfl⟩) <;> assumption
    · intro hv
      by_cases hlt : v.val < L
      · left; exact ⟨⟨v.val, hlt⟩, hv, Fin.ext rfl⟩
      · right
        have hve : embHi ⟨v.val - L, by omega⟩ = v := Fin.ext (by dsimp [embHi]; omega)
        exact ⟨⟨v.val - L, by omega⟩, hve.symm ▸ hv, hve⟩
  · rintro ⟨S_hi, S_lo⟩ _
    let S := S_lo.image embLo ∪ S_hi.image embHi
    have hlo_filt : (S.filter fun v => v.val < L) = S_lo.image embLo := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, hi, rfl⟩ | ⟨j, _, rfl⟩, hlt⟩
        · exact ⟨i, hi, rfl⟩
        · dsimp [embHi] at hlt; omega
      · rintro ⟨i, hi, rfl⟩
        exact ⟨Or.inl ⟨i, hi, rfl⟩, i.isLt⟩
    have hhi_filt : (S.filter fun v => L ≤ v.val) = S_hi.image embHi := by
      ext v
      simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
      constructor
      · rintro ⟨⟨i, _, rfl⟩ | ⟨j, hj, rfl⟩, hge⟩
        · dsimp [embLo] at hge; omega
        · exact ⟨j, hj, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact ⟨Or.inr ⟨j, hj, rfl⟩, by dsimp [embHi]; omega⟩
    have hlo_card : (S.filter fun v => v.val < L).card = S_lo.card := by
      rw [hlo_filt, Finset.card_image_of_injective _ hinjLo]
    have hhi_card : (S.filter fun v => L ≤ v.val).card = S_hi.card := by
      rw [hhi_filt, Finset.card_image_of_injective _ hinjHi]
    let E₁ : Finset (Fin (2 * L) × Fin (2 * L)) :=
      (S_lo.filter fun t => t ∈ S_hi).image fun t => (embLo t, embHi t)
    let E₂ : Finset (Fin (2 * L) × Fin (2 * L)) :=
      (S_lo.filter fun t => nextFin t ∈ S_hi).image fun t => (embLo t, embHi (nextFin t))
    have hE_eq : ((S ×ˢ S).filter fun p => bipartiteCycleRel L p.1 p.2) = E₁ ∪ E₂ := by
      ext ⟨u, v⟩
      simp only [E₁, E₂, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
        Finset.mem_image, S]
      constructor
      · rintro ⟨⟨hu, hv⟩, ⟨hult, hvge, hrel⟩⟩
        rcases hu with ⟨i, hi, rfl⟩ | ⟨i, _, rfl⟩
        · rcases hv with ⟨j, _, rfl⟩ | ⟨j, hj, rfl⟩
          · dsimp [embLo] at hvge; omega
          · have hji : j.val = i.val ∨ j.val = (i.val + 1) % L := by
              dsimp [embLo, embHi] at hrel; omega
            rcases hji with h1 | h2
            · left
              have hij : j = i := Fin.ext h1
              exact ⟨i, ⟨hi, hij ▸ hj⟩, Prod.ext rfl (congrArg embHi hij.symm)⟩
            · right
              have hij : j = nextFin i := Fin.ext (h2.trans (hnext_val i).symm)
              exact ⟨i, ⟨hi, hij ▸ hj⟩, Prod.ext rfl (congrArg embHi hij.symm)⟩
        · dsimp [embHi] at hult; omega
      · rintro (⟨t, ⟨ht1, ht2⟩, hpair⟩ | ⟨t, ⟨ht1, ht2⟩, hpair⟩)
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨⟨Or.inl ⟨t, ht1, rfl⟩, Or.inr ⟨t, ht2, rfl⟩⟩,
            t.isLt, by dsimp [embHi]; omega, Or.inl (by dsimp [embLo, embHi]; omega)⟩
        · rcases Prod.mk.inj hpair with ⟨rfl, rfl⟩
          refine ⟨⟨Or.inl ⟨t, ht1, rfl⟩, Or.inr ⟨nextFin t, ht2, rfl⟩⟩,
            t.isLt, by dsimp [embHi]; omega,
            Or.inr (by dsimp [embLo, embHi]; rw [Nat.add_sub_cancel_left, hnext_val t])⟩
    have hE_disj : Disjoint E₁ E₂ := by
      rw [Finset.disjoint_left]
      intro p h1 h2
      rcases Finset.mem_image.mp h1 with ⟨t₁, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨t₂, _, hp⟩
      rcases Prod.mk.inj hp with ⟨hlo, hhi⟩
      have ht : t₂ = t₁ := hinjLo hlo
      have hhi' : nextFin t₂ = t₁ := hinjHi hhi
      exact finRotate_no_fixed hL t₁ (ht ▸ hhi')
    have hE_card : ((S ×ˢ S).filter fun p => bipartiteCycleRel L p.1 p.2).card =
        ∑ t ∈ S_lo, ((if t ∈ S_hi then 1 else 0) + (if nextFin t ∈ S_hi then 1 else 0)) := by
      rw [hE_eq, Finset.card_union_of_disjoint hE_disj,
        Finset.card_image_of_injective _ (fun a b h => hinjLo (Prod.mk.inj h).1),
        Finset.card_image_of_injective _ (fun a b h => hinjLo (Prod.mk.inj h).1),
        Finset.sum_add_distrib, Finset.sum_boole, Finset.sum_boole]
      simp
    change x_b ^ S_lo.card * x_t ^ S_hi.card *
        y ^ (∑ t ∈ S_lo, ((if t ∈ S_hi then 1 else 0) + (if nextFin t ∈ S_hi then 1 else 0))) =
      x_b ^ (S.filter fun v => v.val < L).card *
      x_t ^ (S.filter fun v => L ≤ v.val).card *
      y ^ ((S ×ˢ S).filter fun p => bipartiteCycleRel L p.1 p.2).card
    rw [hlo_card, hhi_card, hE_card]

private theorem bipartiteSubgraphSum_finRotate {R : Type*} [CommRing R]
    (m : ℕ) (hm : 2 ≤ m) (x_b x_t y : R) :
    bipartiteSubgraphSum (m := m) (finRotate (2 * m)) x_b x_t y =
      bipartiteCycleSum (2 * m) x_b x_t y := by
  unfold bipartiteSubgraphSum bipartiteCycleSum
  let castF : Fin (4 * m) ≃ Fin (2 * (2 * m)) := finCongr (by omega)
  have hcast_val : ∀ v : Fin (4 * m), (castF v).val = v.val := fun _ => rfl
  refine Finset.sum_bij (fun S _ => S.image castF) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · intro S₁ _ S₂ _ h; exact Finset.image_injective castF.injective h
  · intro T _
    refine ⟨T.image castF.symm, Finset.mem_univ _, ?_⟩
    ext v; simp [Finset.mem_image]
  · intro S _
    have hlo : ((S.image castF).filter fun v => v.val < 2 * m).card =
        (S.filter fun v => v.val < 2 * m).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ castF.injective]
      rfl
    have hhi : ((S.image castF).filter fun v => 2 * m ≤ v.val).card =
        (S.filter fun v => 2 * m ≤ v.val).card := by
      rw [Finset.filter_image, Finset.card_image_of_injective _ castF.injective]
      rfl
    have hedge : (((S.image castF) ×ˢ (S.image castF)).filter fun p =>
          bipartiteCycleRel (2 * m) p.1 p.2).card =
        ((S ×ˢ S).filter fun p => cycleInterior m (finRotate (2 * m)) p.1 p.2).card := by
      have hprod : (S.image castF) ×ˢ (S.image castF) =
          (S ×ˢ S).image (Prod.map castF castF) := by
        ext ⟨a, b⟩
        simp only [Finset.mem_product, Finset.mem_image]
        constructor
        · rintro ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩; exact ⟨(x, y), ⟨hx, hy⟩, rfl⟩
        · rintro ⟨⟨x, y⟩, ⟨hx, hy⟩, h⟩
          rcases Prod.mk.inj h with ⟨rfl, rfl⟩
          exact ⟨⟨x, hx, rfl⟩, ⟨y, hy, rfl⟩⟩
      rw [hprod, Finset.filter_image,
        Finset.card_image_of_injective _ (Function.Injective.prodMap castF.injective castF.injective)]
      congr 1; ext ⟨a, b⟩
      simp only [Finset.mem_filter, Prod.map_apply]
      apply and_congr_right
      intro _
      unfold bipartiteCycleRel cycleInterior
      simp only [hcast_val, Fin.ext_iff, finRotate_val (by omega : 2 ≤ 2 * m)]
    rw [hlo, hhi, hedge]

private theorem bipartiteSubgraphSum_doubledRotation {R : Type*} [CommRing R]
    (m : ℕ) (hm : 2 ≤ m) (x_b x_t y : R) :
    bipartiteSubgraphSum (m := m) (doubledRotation m) x_b x_t y =
      (bipartiteCycleSum m x_b x_t y) ^ 2 := by
  unfold bipartiteSubgraphSum bipartiteCycleSum
  rw [sq, Finset.sum_mul_sum, ← Finset.sum_product']
  let emb0 : Fin (2 * m) → Fin (4 * m) := fun v =>
    if v.val < m then ⟨v.val, by omega⟩ else ⟨2 * m + (v.val - m), by omega⟩
  let emb1 : Fin (2 * m) → Fin (4 * m) := fun v =>
    if v.val < m then ⟨m + v.val, by omega⟩ else ⟨3 * m + (v.val - m), by omega⟩
  have hemb0_val : ∀ v : Fin (2 * m),
      (emb0 v).val = if v.val < m then v.val else 2 * m + (v.val - m) := fun v => by
    dsimp only [emb0]; split_ifs <;> rfl
  have hemb1_val : ∀ v : Fin (2 * m),
      (emb1 v).val = if v.val < m then m + v.val else 3 * m + (v.val - m) := fun v => by
    dsimp only [emb1]; split_ifs <;> rfl
  have hinj0 : Function.Injective emb0 := fun a b h => by
    have hv := congrArg Fin.val h; rw [hemb0_val, hemb0_val] at hv
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hinj1 : Function.Injective emb1 := fun a b h => by
    have hv := congrArg Fin.val h; rw [hemb1_val, hemb1_val] at hv
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hv <;> exact Fin.ext (by omega)
  have hdisj_emb : ∀ a b : Fin (2 * m), emb0 a ≠ emb1 b := fun a b h => by
    have hv := congrArg Fin.val h; rw [hemb0_val, hemb1_val] at hv
    have ha := a.isLt; have hb := b.isLt
    split_ifs at hv <;> omega
  have hemb0_lt : ∀ v : Fin (2 * m), (emb0 v).val < 2 * m ↔ v.val < m := fun v => by
    have hv := v.isLt; rw [hemb0_val]; split_ifs <;> omega
  have hemb1_lt : ∀ v : Fin (2 * m), (emb1 v).val < 2 * m ↔ v.val < m := fun v => by
    have hv := v.isLt; rw [hemb1_val]; split_ifs <;> omega
  have hrel00 : ∀ a b : Fin (2 * m),
      cycleInterior m (doubledRotation m) (emb0 a) (emb0 b) ↔ bipartiteCycleRel m a b := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    unfold cycleInterior bipartiteCycleRel
    by_cases ha1 : a.val < m <;> by_cases hb1 : b.val < m
    · have hb0 : (emb0 b).val = b.val := by rw [hemb0_val]; simp only [hb1, ↓reduceIte]
      constructor
      · rintro ⟨_, hge, _⟩; omega
      · rintro ⟨_, hge, _⟩; omega
    · have ha0 : (emb0 a).val = a.val := by rw [hemb0_val]; simp only [ha1, ↓reduceIte]
      have hb0 : (emb0 b).val = 2 * m + (b.val - m) := by rw [hemb0_val]; simp only [hb1, ↓reduceIte]
      constructor
      · rintro ⟨_, _, h⟩
        refine ⟨ha1, by omega, ?_⟩
        dsimp only at h
        rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
        simp only [ha0, hb0, ha1, ↓reduceIte] at h
        omega
      · rintro ⟨_, _, h⟩
        refine ⟨by omega, by omega, ?_⟩
        dsimp only
        rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm]
        simp only [ha0, hb0, ha1, ↓reduceIte]
        omega
    · have ha0 : (emb0 a).val = 2 * m + (a.val - m) := by rw [hemb0_val]; simp only [ha1, ↓reduceIte]
      constructor
      · rintro ⟨hlt, _, _⟩; omega
      · rintro ⟨hlt, _, _⟩; omega
    · have ha0 : (emb0 a).val = 2 * m + (a.val - m) := by rw [hemb0_val]; simp only [ha1, ↓reduceIte]
      constructor
      · rintro ⟨hlt, _, _⟩; omega
      · rintro ⟨hlt, _, _⟩; omega
  have hrel11 : ∀ a b : Fin (2 * m),
      cycleInterior m (doubledRotation m) (emb1 a) (emb1 b) ↔ bipartiteCycleRel m a b := by
    intro a b
    have ha := a.isLt; have hb := b.isLt
    unfold cycleInterior bipartiteCycleRel
    by_cases ha1 : a.val < m <;> by_cases hb1 : b.val < m
    · have hb1v : (emb1 b).val = m + b.val := by rw [hemb1_val]; simp only [hb1, ↓reduceIte]
      constructor
      · rintro ⟨_, hge, _⟩; omega
      · rintro ⟨_, hge, _⟩; omega
    · have ha1v : (emb1 a).val = m + a.val := by rw [hemb1_val]; simp only [ha1, ↓reduceIte]
      have hb1v : (emb1 b).val = 3 * m + (b.val - m) := by rw [hemb1_val]; simp only [hb1, ↓reduceIte]
      have hnot_m : ¬ (m + a.val < m) := by omega
      constructor
      · rintro ⟨_, _, h⟩
        refine ⟨ha1, by omega, ?_⟩
        dsimp only at h
        rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
        simp only [ha1v, hb1v, hnot_m, ↓reduceIte] at h
        have hsub : m + a.val - m = a.val := by omega
        rw [hsub] at h; omega
      · rintro ⟨_, _, h⟩
        refine ⟨by omega, by omega, ?_⟩
        dsimp only
        rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm]
        simp only [ha1v, hb1v, hnot_m, ↓reduceIte]
        have hsub : m + a.val - m = a.val := by omega
        rw [hsub]; omega
    · have ha1v : (emb1 a).val = 3 * m + (a.val - m) := by rw [hemb1_val]; simp only [ha1, ↓reduceIte]
      constructor
      · rintro ⟨hlt, _, _⟩; omega
      · rintro ⟨hlt, _, _⟩; omega
    · have ha1v : (emb1 a).val = 3 * m + (a.val - m) := by rw [hemb1_val]; simp only [ha1, ↓reduceIte]
      constructor
      · rintro ⟨hlt, _, _⟩; omega
      · rintro ⟨hlt, _, _⟩; omega
  have hrel01 : ∀ a b : Fin (2 * m),
      ¬ cycleInterior m (doubledRotation m) (emb0 a) (emb1 b) := by
    intro a b ⟨hlt, hge, h⟩
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val < m <;> by_cases hb1 : b.val < m
    · have hb1v : (emb1 b).val = m + b.val := by rw [hemb1_val]; simp only [hb1, ↓reduceIte]
      omega
    · have ha0 : (emb0 a).val = a.val := by rw [hemb0_val]; simp only [ha1, ↓reduceIte]
      have hb1v : (emb1 b).val = 3 * m + (b.val - m) := by rw [hemb1_val]; simp only [hb1, ↓reduceIte]
      dsimp only at h
      rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
      simp only [ha0, hb1v, ha1, ↓reduceIte] at h
      have hmod : (a.val + 1) % m < m := Nat.mod_lt _ (by omega)
      omega
    · have ha0 : (emb0 a).val = 2 * m + (a.val - m) := by rw [hemb0_val]; simp only [ha1, ↓reduceIte]
      omega
    · have ha0 : (emb0 a).val = 2 * m + (a.val - m) := by rw [hemb0_val]; simp only [ha1, ↓reduceIte]
      omega
  have hrel10 : ∀ a b : Fin (2 * m),
      ¬ cycleInterior m (doubledRotation m) (emb1 a) (emb0 b) := by
    intro a b ⟨hlt, hge, h⟩
    have ha := a.isLt; have hb := b.isLt
    by_cases ha1 : a.val < m <;> by_cases hb1 : b.val < m
    · have hb0 : (emb0 b).val = b.val := by rw [hemb0_val]; simp only [hb1, ↓reduceIte]
      omega
    · have ha1v : (emb1 a).val = m + a.val := by rw [hemb1_val]; simp only [ha1, ↓reduceIte]
      have hb0 : (emb0 b).val = 2 * m + (b.val - m) := by rw [hemb0_val]; simp only [hb1, ↓reduceIte]
      have hnot_m : ¬ (m + a.val < m) := by omega
      dsimp only at h
      rw [Fin.ext_iff, Fin.ext_iff, doubledRotation_val hm] at h
      simp only [ha1v, hb0, hnot_m, ↓reduceIte] at h
      omega
    · have ha1v : (emb1 a).val = 3 * m + (a.val - m) := by rw [hemb1_val]; simp only [ha1, ↓reduceIte]
      omega
    · have ha1v : (emb1 a).val = 3 * m + (a.val - m) := by rw [hemb1_val]; simp only [ha1, ↓reduceIte]
      omega
  symm
  refine Finset.sum_bij (fun p _ => p.1.image emb0 ∪ p.2.image emb1) ?_ ?_ ?_ ?_
  · intro _ _; exact Finset.mem_univ _
  · rintro ⟨A₁, B₁⟩ _ ⟨A₂, B₂⟩ _ heq
    have hA : A₁ = A₂ := by
      ext a
      have hm' : emb0 a ∈ A₁.image emb0 ∪ B₁.image emb1 ↔
          emb0 a ∈ A₂.image emb0 ∪ B₂.image emb1 := by rw [heq]
      have hnot : ∀ B : Finset (Fin (2 * m)), emb0 a ∉ B.image emb1 := fun B hB => by
        rcases Finset.mem_image.mp hB with ⟨b, _, hb⟩; exact hdisj_emb a b hb.symm
      simp only [Finset.mem_union, hnot, or_false, Finset.mem_image, hinj0.eq_iff,
        exists_eq_right] at hm'
      exact hm'
    have hB : B₁ = B₂ := by
      ext b
      have hm' : emb1 b ∈ A₁.image emb0 ∪ B₁.image emb1 ↔
          emb1 b ∈ A₂.image emb0 ∪ B₂.image emb1 := by rw [heq]
      have hnot : ∀ A : Finset (Fin (2 * m)), emb1 b ∉ A.image emb0 := fun A hA => by
        rcases Finset.mem_image.mp hA with ⟨a, _, ha⟩; exact hdisj_emb a b ha
      simp only [Finset.mem_union, hnot, false_or, Finset.mem_image, hinj1.eq_iff,
        exists_eq_right] at hm'
      exact hm'
    exact Prod.ext hA hB
  · intro S _
    let A : Finset (Fin (2 * m)) := Finset.univ.filter fun a => emb0 a ∈ S
    let B : Finset (Fin (2 * m)) := Finset.univ.filter fun b => emb1 b ∈ S
    refine ⟨(A, B), Finset.mem_univ _, ?_⟩
    ext v
    simp only [A, B, Finset.mem_union, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro (⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩) <;> assumption
    · intro hv
      have hvlt := v.isLt
      by_cases h1 : v.val < m
      · left
        have he : emb0 ⟨v.val, by omega⟩ = v := by
          apply Fin.ext; dsimp [emb0]; simp only [h1, ↓reduceIte]
        exact ⟨⟨v.val, by omega⟩, he.symm ▸ hv, he⟩
      · by_cases h2 : v.val < 2 * m
        · right
          have hltm : v.val - m < m := by omega
          have he : emb1 ⟨v.val - m, by omega⟩ = v := by
            apply Fin.ext; rw [hemb1_val]; simp only [hltm, ↓reduceIte]; omega
          exact ⟨⟨v.val - m, by omega⟩, he.symm ▸ hv, he⟩
        · by_cases h3 : v.val < 3 * m
          · left
            have hnotm : ¬ (m + (v.val - 2 * m) < m) := by omega
            have he : emb0 ⟨m + (v.val - 2 * m), by omega⟩ = v := by
              apply Fin.ext; rw [hemb0_val]; simp only [hnotm, ↓reduceIte]; omega
            exact ⟨⟨m + (v.val - 2 * m), by omega⟩, he.symm ▸ hv, he⟩
          · right
            have hnotm : ¬ (m + (v.val - 3 * m) < m) := by omega
            have he : emb1 ⟨m + (v.val - 3 * m), by omega⟩ = v := by
              apply Fin.ext; rw [hemb1_val]; simp only [hnotm, ↓reduceIte]; omega
            exact ⟨⟨m + (v.val - 3 * m), by omega⟩, he.symm ▸ hv, he⟩
  · rintro ⟨A, B⟩ _
    let S := A.image emb0 ∪ B.image emb1
    have hdisj_AB : ∀ X Y : Finset (Fin (2 * m)), Disjoint (X.image emb0) (Y.image emb1) := by
      intro X Y; rw [Finset.disjoint_left]; intro v h1 h2
      rcases Finset.mem_image.mp h1 with ⟨a, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨b, _, hb⟩
      exact hdisj_emb a b hb.symm
    have hlo : (S.filter fun v => v.val < 2 * m).card =
        (A.filter fun v => v.val < m).card + (B.filter fun v => v.val < m).card := by
      have heq : (S.filter fun v => v.val < 2 * m) =
          (A.filter fun v => v.val < m).image emb0 ∪ (B.filter fun v => v.val < m).image emb1 := by
        ext v; simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hlt⟩
          · exact Or.inl ⟨a, ⟨ha, (hemb0_lt a).mp hlt⟩, rfl⟩
          · exact Or.inr ⟨b, ⟨hb, (hemb1_lt b).mp hlt⟩, rfl⟩
        · rintro (⟨a, ⟨ha, hlt⟩, rfl⟩ | ⟨b, ⟨hb, hlt⟩, rfl⟩)
          · exact ⟨Or.inl ⟨a, ha, rfl⟩, (hemb0_lt a).mpr hlt⟩
          · exact ⟨Or.inr ⟨b, hb, rfl⟩, (hemb1_lt b).mpr hlt⟩
      rw [heq, Finset.card_union_of_disjoint (hdisj_AB _ _),
        Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1]
    have hhi : (S.filter fun v => 2 * m ≤ v.val).card =
        (A.filter fun v => m ≤ v.val).card + (B.filter fun v => m ≤ v.val).card := by
      have heq : (S.filter fun v => 2 * m ≤ v.val) =
          (A.filter fun v => m ≤ v.val).image emb0 ∪ (B.filter fun v => m ≤ v.val).image emb1 := by
        ext v; simp only [S, Finset.mem_filter, Finset.mem_union, Finset.mem_image]
        constructor
        · rintro ⟨⟨a, ha, rfl⟩ | ⟨b, hb, rfl⟩, hge⟩
          · have hlt := hemb0_lt a; exact Or.inl ⟨a, ⟨ha, by omega⟩, rfl⟩
          · have hlt := hemb1_lt b; exact Or.inr ⟨b, ⟨hb, by omega⟩, rfl⟩
        · rintro (⟨a, ⟨ha, hge⟩, rfl⟩ | ⟨b, ⟨hb, hge⟩, rfl⟩)
          · have hlt := hemb0_lt a; exact ⟨Or.inl ⟨a, ha, rfl⟩, by omega⟩
          · have hlt := hemb1_lt b; exact ⟨Or.inr ⟨b, hb, rfl⟩, by omega⟩
      rw [heq, Finset.card_union_of_disjoint (hdisj_AB _ _),
        Finset.card_image_of_injective _ hinj0, Finset.card_image_of_injective _ hinj1]
    have hedge : ((S ×ˢ S).filter fun p => cycleInterior m (doubledRotation m) p.1 p.2).card =
        ((A ×ˢ A).filter fun p => bipartiteCycleRel m p.1 p.2).card +
        ((B ×ˢ B).filter fun p => bipartiteCycleRel m p.1 p.2).card := by
      let E₀ := ((A ×ˢ A).filter fun p => bipartiteCycleRel m p.1 p.2).image (Prod.map emb0 emb0)
      let E₁ := ((B ×ˢ B).filter fun p => bipartiteCycleRel m p.1 p.2).image (Prod.map emb1 emb1)
      have heq : ((S ×ˢ S).filter fun p => cycleInterior m (doubledRotation m) p.1 p.2) =
          E₀ ∪ E₁ := by
        ext ⟨u, v⟩
        simp only [E₀, E₁, S, Finset.mem_filter, Finset.mem_product, Finset.mem_union,
          Finset.mem_image]
        constructor
        · rintro ⟨⟨hu, hv⟩, hrel⟩
          rcases hu with ⟨a, ha, rfl⟩ | ⟨a, ha, rfl⟩ <;> rcases hv with ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
          · exact Or.inl ⟨(a, b), ⟨⟨ha, hb⟩, (hrel00 a b).mp hrel⟩, rfl⟩
          · exact False.elim (hrel01 a b hrel)
          · exact False.elim (hrel10 a b hrel)
          · exact Or.inr ⟨(a, b), ⟨⟨ha, hb⟩, (hrel11 a b).mp hrel⟩, rfl⟩
        · rintro (⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hrel⟩, h⟩ | ⟨⟨a, b⟩, ⟨⟨ha, hb⟩, hrel⟩, h⟩)
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨⟨Or.inl ⟨a, ha, rfl⟩, Or.inl ⟨b, hb, rfl⟩⟩, (hrel00 a b).mpr hrel⟩
          · rcases Prod.mk.inj h with ⟨rfl, rfl⟩
            exact ⟨⟨Or.inr ⟨a, ha, rfl⟩, Or.inr ⟨b, hb, rfl⟩⟩, (hrel11 a b).mpr hrel⟩
      have hdisj_E : Disjoint E₀ E₁ := by
        rw [Finset.disjoint_left]; intro p h1 h2
        rcases Finset.mem_image.mp h1 with ⟨⟨a, _⟩, _, rfl⟩
        rcases Finset.mem_image.mp h2 with ⟨⟨b, _⟩, _, hp⟩
        exact hdisj_emb a b (Prod.mk.inj hp).1.symm
      rw [heq, Finset.card_union_of_disjoint hdisj_E,
        Finset.card_image_of_injective _ (Function.Injective.prodMap hinj0 hinj0),
        Finset.card_image_of_injective _ (Function.Injective.prodMap hinj1 hinj1)]
    change (x_b ^ (A.filter fun v => v.val < m).card * x_t ^ (A.filter fun v => m ≤ v.val).card *
        y ^ ((A ×ˢ A).filter fun p => bipartiteCycleRel m p.1 p.2).card) *
      (x_b ^ (B.filter fun v => v.val < m).card * x_t ^ (B.filter fun v => m ≤ v.val).card *
        y ^ ((B ×ˢ B).filter fun p => bipartiteCycleRel m p.1 p.2).card) =
      x_b ^ (S.filter fun v => v.val < 2 * m).card * x_t ^ (S.filter fun v => 2 * m ≤ v.val).card *
        y ^ ((S ×ˢ S).filter fun p => cycleInterior m (doubledRotation m) p.1 p.2).card
    rw [hlo, hhi, hedge, pow_add, pow_add, pow_add]
    ring

/-- Exact three-variable induced-subgraph enumerator difference between the split interior
`cycleInterior m (doubledRotation m)` and the single-cycle interior
`cycleInterior m (finRotate (2 * m))` over any commutative ring `R`, derived directly from
`bipartite_transfer_trace_identity`. Note that in characteristic `2` the factor `2` makes the
difference evaluate to `0`. -/
theorem cycle_bipartite_subgraph_sum_difference {R : Type*} [CommRing R]
    (m : ℕ) (hm : 2 ≤ m) (x_b x_t y : R) :
    bipartiteSubgraphSum (m := m) (doubledRotation m) x_b x_t y -
      bipartiteSubgraphSum (m := m) (finRotate (2 * m)) x_b x_t y =
      2 * x_b ^ m * x_t ^ m * (1 - y) ^ (2 * m) := by
  rw [bipartiteSubgraphSum_doubledRotation m hm,
      bipartiteSubgraphSum_finRotate m hm,
      ← bipartite_trace_eq_bipartiteCycleSum m hm,
      ← bipartite_trace_eq_bipartiteCycleSum (2 * m) (by omega)]
  exact bipartite_transfer_trace_identity x_b x_t y m

/-- Exact all-`j` antichain histogram separation between `cycleSinglePoset m` and
`cycleSplitPoset m`: identical at every `j ≠ 2 * m`, and `2` versus `4` at `j = 2 * m`. -/
theorem cycle_antichain_exact_separation (m : ℕ) (hm : 2 ≤ m) :
    (∀ j, antichainHistogram (cycleSplitPoset m).before j =
      antichainHistogram (cycleSinglePoset m).before j + if j = 2 * m then 2 else 0) ∧
    antichainHistogram (cycleSinglePoset m).before (2 * m) = 2 ∧
    antichainHistogram (cycleSplitPoset m).before (2 * m) = 4 := by
  have hdiff : ∀ j, antichainHistogram (cycleSplitPoset m).before j =
      antichainHistogram (cycleSinglePoset m).before j + if j = 2 * m then 2 else 0 := by
    intro j
    have hpoly := congrArg (fun p : Polynomial ℤ => p.coeff j) (cycle_antichain_poly_difference m hm)
    rw [Polynomial.coeff_sub, antichainPoly_coeff, antichainPoly_coeff,
      show (2 : Polynomial ℤ) * Polynomial.X ^ (2 * m) =
        Polynomial.C (2 : ℤ) * Polynomial.X ^ (2 * m) by simp,
      Polynomial.coeff_C_mul_X_pow] at hpoly
    by_cases hj : j = 2 * m
    · subst hj
      rw [ite_eq_left_iff.mpr fun h => False.elim (h rfl)] at hpoly ⊢
      omega
    · rw [ite_eq_right_iff.mpr fun h => False.elim (hj h)] at hpoly ⊢
      omega
  have hsingle2m : antichainHistogram (cycleSinglePoset m).before (2 * m) = 2 := by
    change antichainHistogram (addBoundsRel (cycleInterior m (finRotate (2 * m)))) (2 * m) = 2
    rw [antichainHistogram_addBounds_eq,
      ite_eq_right_iff.mpr (by omega), add_zero]
    obtain ⟨e1⟩ := cycleSingle_iso_altCycle m hm
    rw [antichainHistogram_congr e1]
    unfold antichainHistogram
    let evens : Finset (Fin (2 * (2 * m))) := Finset.univ.filter fun x => x.val % 2 = 0
    let odds : Finset (Fin (2 * (2 * m))) := Finset.univ.filter fun x => x.val % 2 = 1
    let z0 : Fin (2 * (2 * m)) := ⟨0, by omega⟩
    have hcard_e : evens.card = 2 * m := by
      have heq : evens = (Finset.univ : Finset (Fin (2 * m))).image
          (fun i => ⟨2 * i.val, by omega⟩) := by
        ext x
        simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨x.val / 2, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨i, hi⟩ => by rw [← hi]; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun a b h => by
        have hv := congrArg Fin.val h; dsimp at hv; exact Fin.ext (by omega)),
        Finset.card_univ, Fintype.card_fin]
    have hcard_o : odds.card = 2 * m := by
      have hdisj : Disjoint evens odds := by
        rw [Finset.disjoint_left]; intro x h1 h2
        have a1 := (Finset.mem_filter.mp h1).2; have a2 := (Finset.mem_filter.mp h2).2; omega
      have hunion : evens ∪ odds = Finset.univ := by
        ext x; simp only [evens, odds, Finset.mem_union, Finset.mem_filter, Finset.mem_univ,
          true_and, iff_true]; omega
      have htot := Finset.card_union_of_disjoint hdisj
      rw [hunion, Finset.card_univ, Fintype.card_fin, hcard_e] at htot
      omega
    have hne_eo : evens ≠ odds := by
      intro h
      have h0 : z0 ∈ evens := by simp [evens, z0]
      rw [h] at h0; simp [odds, z0] at h0
    have hpair : ((Finset.univ : Finset (Fin (2 * (2 * m)))).powersetCard (2 * m)).filter
        (DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain
          (altCycleRel (2 * m))) = {evens, odds} := by
      ext s
      simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        Finset.mem_insert, Finset.mem_singleton]
      constructor
      · rintro ⟨hsc, hanti⟩
        let next : Fin (2 * (2 * m)) ≃ Fin (2 * (2 * m)) := finRotate (2 * (2 * m))
        have hnext_val : ∀ x : Fin (2 * (2 * m)), (next x).val = (x.val + 1) % (2 * (2 * m)) :=
          fun x => finRotate_val (by omega) x
        have hdisj_next : Disjoint s (s.image next) := by
          rw [Finset.disjoint_left]
          intro y hy1 hy2
          rcases Finset.mem_image.mp hy2 with ⟨x, hx, rfl⟩
          have hadj : undirEdge (altCycleRel (2 * m)) x (next x) :=
            (altCycleRel_undir_iff x (next x)).mpr (Or.inl (hnext_val x).symm)
          rcases hadj with h | h
          · exact hanti x hx (next x) hy1 h
          · exact hanti (next x) hy1 x hx h
        have hunion_next : s ∪ s.image next = Finset.univ := by
          apply Finset.eq_univ_of_card
          rw [Finset.card_union_of_disjoint hdisj_next,
            Finset.card_image_of_injective _ next.injective, hsc, Fintype.card_fin]
          omega
        have htoggle : ∀ x : Fin (2 * (2 * m)), x ∈ s ↔ next x ∉ s := by
          intro x
          constructor
          · intro hx hnx
            exact Finset.disjoint_left.mp hdisj_next hnx (Finset.mem_image_of_mem next hx)
          · intro hnx
            have hmem : next x ∈ s ∪ s.image next := by rw [hunion_next]; exact Finset.mem_univ _
            rcases Finset.mem_union.mp hmem with h1 | h2
            · exact False.elim (hnx h1)
            · rcases Finset.mem_image.mp h2 with ⟨z, hz, hzx⟩
              exact next.injective hzx ▸ hz
        have hstep2 : ∀ x : Fin (2 * (2 * m)), x ∈ s ↔ next (next x) ∈ s := fun x => by
          rw [htoggle x, htoggle (next x), not_not]
        have hpar : ∀ k : ℕ, ∀ hk : k < 2 * (2 * m),
            (⟨k, hk⟩ : Fin (2 * (2 * m))) ∈ s ↔
              (if k % 2 = 0 then z0 ∈ s else z0 ∉ s) := by
          intro k
          induction k using Nat.strongRecOn with
          | ind k ih =>
            intro hk
            rcases k with _ | _ | k'
            · simp [z0]
            · have h1 : (⟨1, hk⟩ : Fin (2 * (2 * m))) = next z0 :=
                Fin.ext (by rw [hnext_val]; dsimp [z0]; exact (Nat.mod_eq_of_lt hk).symm)
              rw [h1]
              have h1mod : (0 + 1) % 2 ≠ 0 := by omega
              simp only [h1mod, ↓reduceIte]
              have ht0 := htoggle z0
              tauto
            · have h2 : (⟨k' + 2, hk⟩ : Fin (2 * (2 * m))) = next (next ⟨k', by omega⟩) := by
                apply Fin.ext
                rw [hnext_val, hnext_val]
                dsimp
                rw [mod_add_left_eq, Nat.mod_eq_of_lt hk]
              rw [h2, ← hstep2 ⟨k', by omega⟩, ih k' (by omega) (by omega)]
              have hmod : (k' + 2) % 2 = k' % 2 := by omega
              rw [hmod]
        by_cases h0 : z0 ∈ s
        · left
          ext x
          have hx := hpar x.val x.isLt
          have hxeq : (⟨x.val, x.isLt⟩ : Fin (2 * (2 * m))) = x := rfl
          rw [hxeq] at hx
          simp only [evens, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hx]
          split_ifs with hp <;> simp [h0, hp]
        · right
          ext x
          have hx := hpar x.val x.isLt
          have hxeq : (⟨x.val, x.isLt⟩ : Fin (2 * (2 * m))) = x := rfl
          rw [hxeq] at hx
          simp only [odds, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hx]
          split_ifs with hp
          · simp [h0, show x.val % 2 ≠ 1 by omega]
          · simp [h0, show x.val % 2 = 1 by omega]
      · rintro (rfl | rfl)
        · refine ⟨hcard_e, fun a ha b hb hab => ?_⟩
          have a0 := (Finset.mem_filter.mp ha).2
          rcases hab with ⟨a1, _⟩; omega
        · refine ⟨hcard_o, fun a ha b hb hab => ?_⟩
          have b1 := (Finset.mem_filter.mp hb).2
          rcases hab with ⟨a1, h1 | h2⟩
          · have := Nat.mod_mod_of_dvd (a.val + 1) (dvd_mul_right 2 (2 * m))
            rw [h1] at this; omega
          · have := Nat.mod_mod_of_dvd (b.val + 1) (dvd_mul_right 2 (2 * m))
            rw [h2] at this; omega
    rw [hpair, Finset.card_pair hne_eo]
  refine ⟨hdiff, hsingle2m, ?_⟩
  have h2 := hdiff (2 * m)
  simp only [↓reduceIte, hsingle2m] at h2
  exact h2

/-! ### Exact alternating `2 * m`-cycle card separation (`degreeCardCount`: `0` versus `2`) -/

private theorem multiset_map_eq_replicate_iff {α : Type*} (u : Finset α) (f : α → ℕ)
    (k c : ℕ) (hcard : u.card = k) :
    u.val.map f = Multiset.replicate k c ↔ ∀ x ∈ u, f x = c := by
  constructor
  · intro h x hx
    have hmem : f x ∈ Multiset.replicate k c := h ▸ Multiset.mem_map_of_mem f hx
    exact Multiset.eq_of_mem_replicate hmem
  · intro h
    rw [Multiset.map_congr rfl (fun x hx => h x hx), Multiset.map_const']
    change Multiset.replicate u.card c = Multiset.replicate k c
    rw [hcard]

private theorem cycleInterior_undir_neighbors {m : ℕ} (σ : Equiv.Perm (Fin (2 * m)))
    (hσ : ∀ i, σ i ≠ i) (x : Fin (4 * m)) :
    (Finset.univ.filter fun y : Fin (4 * m) =>
      cycleInterior m σ x y ∨ cycleInterior m σ y x).card = 2 := by
  have hdisj : Disjoint
      (Finset.univ.filter fun y : Fin (4 * m) => cycleInterior m σ x y)
      (Finset.univ.filter fun y : Fin (4 * m) => cycleInterior m σ y x) := by
    rw [Finset.disjoint_left]
    intro y h1 h2
    have r1 := (Finset.mem_filter.mp h1).2
    have r2 := (Finset.mem_filter.mp h2).2
    exact cycleInterior_no_chain3 σ x y x ⟨r1, r2⟩
  have hunion : (Finset.univ.filter fun y : Fin (4 * m) =>
      cycleInterior m σ x y ∨ cycleInterior m σ y x) =
      (Finset.univ.filter fun y : Fin (4 * m) => cycleInterior m σ x y) ∪
      (Finset.univ.filter fun y : Fin (4 * m) => cycleInterior m σ y x) := by
    ext y; simp [Finset.mem_union]
  rw [hunion, Finset.card_union_of_disjoint hdisj]
  change outDeg (cycleInterior m σ) x + inDeg (cycleInterior m σ) x = 2
  rw [cycleInterior_outDeg σ hσ x, cycleInterior_inDeg σ hσ x]
  split_ifs <;> omega

private theorem two_regular_card_iff_closed_orbit {m : ℕ} (hm : 2 ≤ m)
    (σ : Equiv.Perm (Fin (2 * m))) (hσ : ∀ i, σ i ≠ i)
    (u : Finset (Fin (4 * m + 2))) :
    (u.card = 2 * m ∧
      u.val.map (fun a => (u.filter fun b =>
        (cyclePoset m σ).before a b ∨ (cyclePoset m σ).before b a).card) =
        Multiset.replicate (2 * m) 2) ↔
    ∃ S : Finset (Fin (2 * m)),
      S.card = m ∧ (∀ i ∈ S, σ i ∈ S) ∧
      u = (S.image (fun i => embInt4 m (loV m i))) ∪
          (S.image (fun i => embInt4 m (hiV m i))) := by
  constructor
  · rintro ⟨hucard, hdeg_ms⟩
    have hdeg := (multiset_map_eq_replicate_iff u _ (2 * m) 2 hucard).mp hdeg_ms
    have h0not : (0 : Fin (4 * m + 2)) ∉ u := by
      intro h0
      have hd := hdeg 0 h0
      have hsub : u.erase 0 ⊆ u.filter (fun b =>
          (cyclePoset m σ).before 0 b ∨ (cyclePoset m σ).before b 0) := by
        intro b hb
        rw [Finset.mem_erase] at hb
        exact Finset.mem_filter.mpr ⟨hb.2, Or.inl ((cyclePoset m σ).bot_before b hb.1)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem h0, hucard, hd] at hle
      omega
    have htnot : (⟨4 * m + 1, by omega⟩ : Fin (4 * m + 2)) ∉ u := by
      intro ht
      have hd := hdeg ⟨4 * m + 1, by omega⟩ ht
      have hsub : u.erase ⟨4 * m + 1, by omega⟩ ⊆ u.filter (fun b =>
          (cyclePoset m σ).before ⟨4 * m + 1, by omega⟩ b ∨
          (cyclePoset m σ).before b ⟨4 * m + 1, by omega⟩) := by
        intro b hb
        rw [Finset.mem_erase] at hb
        exact Finset.mem_filter.mpr ⟨hb.2, Or.inr ((cyclePoset m σ).before_top b hb.1)⟩
      have hle := Finset.card_le_card hsub
      rw [Finset.card_erase_of_mem ht, hucard, hd] at hle
      omega
    let t : Finset (Fin (4 * m)) := Finset.univ.filter (fun x => embInt4 m x ∈ u)
    have ht_img : t.image (embInt4 m) = u := by
      ext y
      simp only [t, Finset.mem_image, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · rintro ⟨x, hx, rfl⟩; exact hx
      · intro hy
        have hy0 : y.val ≠ 0 := fun h => h0not ((Fin.ext h : y = 0) ▸ hy)
        have hyt : y.val ≠ 4 * m + 1 := fun h => htnot ((Fin.ext h : y = ⟨4 * m + 1, by omega⟩) ▸ hy)
        have hylt := y.isLt
        have hye : embInt4 m ⟨y.val - 1, by omega⟩ = y := Fin.ext (by dsimp [embInt4]; omega)
        exact ⟨⟨y.val - 1, by omega⟩, hye.symm ▸ hy, hye⟩
    have ht_card : t.card = 2 * m := by
      rw [← Finset.card_image_of_injective t embInt4_inj, ht_img, hucard]
    have ht_closed : ∀ x ∈ t, ∀ y : Fin (4 * m),
        (cycleInterior m σ x y ∨ cycleInterior m σ y x) → y ∈ t := by
      intro x hx y hxy
      have hxu : embInt4 m x ∈ u := (Finset.mem_filter.mp hx).2
      have hdu := hdeg (embInt4 m x) hxu
      have hfilt_eq : (u.filter fun b =>
          (cyclePoset m σ).before (embInt4 m x) b ∨ (cyclePoset m σ).before b (embInt4 m x)) =
          (t.filter fun z => cycleInterior m σ x z ∨ cycleInterior m σ z x).image (embInt4 m) := by
        rw [← ht_img]
        ext b
        simp only [Finset.mem_filter, Finset.mem_image]
        constructor
        · rintro ⟨⟨z, hz, rfl⟩, hrel⟩
          refine ⟨z, ⟨hz, ?_⟩, rfl⟩
          rcases hrel with h | h
          · rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
            · dsimp [embInt4] at h0; omega
            · dsimp [embInt4] at ht; omega
            · exact Or.inl (by simpa [embInt4] using hR)
          · rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
            · dsimp [embInt4] at h0; omega
            · dsimp [embInt4] at ht; omega
            · exact Or.inr (by simpa [embInt4] using hR)
        · rintro ⟨z, ⟨hz, hrel⟩, rfl⟩
          refine ⟨⟨z, hz, rfl⟩, ?_⟩
          rcases hrel with h | h
          · exact Or.inl (Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩, by simpa [embInt4] using h⟩))
          · exact Or.inr (Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩, by simpa [embInt4] using h⟩))
      rw [hfilt_eq, Finset.card_image_of_injective _ embInt4_inj] at hdu
      have hall_eq : (t.filter fun z => cycleInterior m σ x z ∨ cycleInterior m σ z x) =
          Finset.univ.filter fun z => cycleInterior m σ x z ∨ cycleInterior m σ z x := by
        apply Finset.eq_of_subset_of_card_le
        · intro z hz; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (Finset.mem_filter.mp hz).2⟩
        · rw [cycleInterior_undir_neighbors σ hσ x, hdu]
      have hym : y ∈ t.filter fun z => cycleInterior m σ x z ∨ cycleInterior m σ z x := by
        rw [hall_eq]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hxy⟩
      exact (Finset.mem_filter.mp hym).1
    let S : Finset (Fin (2 * m)) := Finset.univ.filter (fun i => loV m i ∈ t)
    have hlo_hi : ∀ i : Fin (2 * m), loV m i ∈ t ↔ hiV m i ∈ t := by
      intro i
      have hedge : cycleInterior m σ (loV m i) (hiV m i) :=
        (cycleInterior_iff_lo_hi σ i i).mpr (Or.inl rfl)
      exact ⟨fun h => ht_closed _ h _ (Or.inl hedge), fun h => ht_closed _ h _ (Or.inr hedge)⟩
    have hS_closed : ∀ i ∈ S, σ i ∈ S := by
      intro i hi
      have hloi : loV m i ∈ t := (Finset.mem_filter.mp hi).2
      have hhis : hiV m (σ i) ∈ t := ht_closed _ hloi _ (Or.inl ((cycleInterior_iff_lo_hi σ i (σ i)).mpr (Or.inr rfl)))
      exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, (hlo_hi (σ i)).mpr hhis⟩
    have ht_eq : t = S.image (loV m) ∪ S.image (hiV m) := by
      ext x
      simp only [Finset.mem_union, Finset.mem_image, S, Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro hx
        by_cases hlt : x.val < 2 * m
        · left; exact ⟨⟨x.val, hlt⟩, hx, Fin.ext rfl⟩
        · right
          have hxe : hiV m ⟨x.val - 2 * m, by omega⟩ = x := Fin.ext (by dsimp [hiV]; omega)
          exact ⟨⟨x.val - 2 * m, by omega⟩, (hlo_hi _).mpr (hxe.symm ▸ hx), hxe⟩
      · rintro (⟨i, hi, rfl⟩ | ⟨i, hi, rfl⟩)
        · exact hi
        · exact (hlo_hi i).mp hi
    have hdisj_lh : Disjoint (S.image (loV m)) (S.image (hiV m)) := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj; dsimp [loV, hiV] at hv; omega
    have hS_card : S.card = m := by
      have hc := ht_card
      rw [ht_eq, Finset.card_union_of_disjoint hdisj_lh,
        Finset.card_image_of_injective _ loV_inj, Finset.card_image_of_injective _ hiV_inj] at hc
      omega
    refine ⟨S, hS_card, hS_closed, ?_⟩
    rw [← ht_img, ht_eq, Finset.image_union, Finset.image_image, Finset.image_image]
    rfl
  · rintro ⟨S, hScard, hSclosed, rfl⟩
    let uL := S.image (fun i => embInt4 m (loV m i))
    let uH := S.image (fun i => embInt4 m (hiV m i))
    have hdisj : Disjoint uL uH := by
      rw [Finset.disjoint_left]
      intro x h1 h2
      rcases Finset.mem_image.mp h1 with ⟨i, _, rfl⟩
      rcases Finset.mem_image.mp h2 with ⟨j, _, hj⟩
      have hv := congrArg Fin.val hj; dsimp [embInt4, loV, hiV] at hv; omega
    have hucard : (uL ∪ uH).card = 2 * m := by
      rw [Finset.card_union_of_disjoint hdisj,
        Finset.card_image_of_injective _ (fun _ _ h => loV_inj (embInt4_inj h)),
        Finset.card_image_of_injective _ (fun _ _ h => hiV_inj (embInt4_inj h)), hScard]
      omega
    refine ⟨hucard, (multiset_map_eq_replicate_iff _ _ (2 * m) 2 hucard).mpr ?_⟩
    have hS_symm : ∀ i ∈ S, σ.symm i ∈ S := by
      have himg : S.image σ = S := by
        apply Finset.eq_of_subset_of_card_le
        · intro j hj; rcases Finset.mem_image.mp hj with ⟨i, hi, rfl⟩; exact hSclosed i hi
        · rw [Finset.card_image_of_injective _ σ.injective]
      intro i hi
      have hmem : i ∈ S.image σ := by rwa [himg]
      rcases Finset.mem_image.mp hmem with ⟨k, hk, hki⟩
      have : σ.symm i = k := by rw [← hki, Equiv.symm_apply_apply]
      rwa [this]
    intro x hx
    rcases Finset.mem_union.mp hx with hxL | hxH
    · rcases Finset.mem_image.mp hxL with ⟨i, hi, rfl⟩
      have hnb : ((uL ∪ uH).filter fun b =>
          (cyclePoset m σ).before (embInt4 m (loV m i)) b ∨
          (cyclePoset m σ).before b (embInt4 m (loV m i))) =
          {embInt4 m (hiV m i), embInt4 m (hiV m (σ i))} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hb, hrel⟩
          rcases Finset.mem_union.mp hb with hbL | hbH
          · rcases Finset.mem_image.mp hbL with ⟨j, _, rfl⟩
            exfalso
            rcases hrel with h | h <;>
              (rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
               · dsimp [embInt4] at h0; omega
               · dsimp [embInt4] at ht; omega
               · rcases hR with ⟨_, hge, _⟩; dsimp [embInt4, loV] at hge; omega)
          · rcases Finset.mem_image.mp hbH with ⟨j, _, rfl⟩
            rcases hrel with h | h
            · rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
              · dsimp [embInt4] at h0; omega
              · dsimp [embInt4] at ht; omega
              · have hR' : cycleInterior m σ (loV m i) (hiV m j) := by simpa [embInt4] using hR
                rcases (cycleInterior_iff_lo_hi σ i j).mp hR' with rfl | rfl
                · left; rfl
                · right; rfl
            · rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
              · dsimp [embInt4] at h0; omega
              · dsimp [embInt4] at ht; omega
              · rcases hR with ⟨hlt, _, _⟩; dsimp [embInt4, hiV] at hlt; omega
        · rintro (rfl | rfl)
          · refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ hi), Or.inl ?_⟩
            exact Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              by simpa [embInt4] using (cycleInterior_iff_lo_hi σ i i).mpr (Or.inl rfl)⟩)
          · refine ⟨Finset.mem_union_right _ (Finset.mem_image_of_mem _ (hSclosed i hi)), Or.inl ?_⟩
            exact Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              by simpa [embInt4] using (cycleInterior_iff_lo_hi σ i (σ i)).mpr (Or.inr rfl)⟩)
      rw [hnb, Finset.card_pair]
      intro h; exact hσ i (hiV_inj (embInt4_inj h)).symm
    · rcases Finset.mem_image.mp hxH with ⟨j, hj, rfl⟩
      have hnb : ((uL ∪ uH).filter fun b =>
          (cyclePoset m σ).before (embInt4 m (hiV m j)) b ∨
          (cyclePoset m σ).before b (embInt4 m (hiV m j))) =
          {embInt4 m (loV m j), embInt4 m (loV m (σ.symm j))} := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_insert, Finset.mem_singleton]
        constructor
        · rintro ⟨hb, hrel⟩
          rcases Finset.mem_union.mp hb with hbL | hbH
          · rcases Finset.mem_image.mp hbL with ⟨i, _, rfl⟩
            rcases hrel with h | h
            · rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
              · dsimp [embInt4] at h0; omega
              · dsimp [embInt4] at ht; omega
              · rcases hR with ⟨hlt, _, _⟩; dsimp [embInt4, hiV] at hlt; omega
            · rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
              · dsimp [embInt4] at h0; omega
              · dsimp [embInt4] at ht; omega
              · have hR' : cycleInterior m σ (loV m i) (hiV m j) := by simpa [embInt4] using hR
                rcases (cycleInterior_iff_lo_hi σ i j).mp hR' with hji | hjs
                · left; rw [hji]
                · right; rw [hjs, Equiv.symm_apply_apply]
          · rcases Finset.mem_image.mp hbH with ⟨i, _, rfl⟩
            exfalso
            rcases hrel with h | h <;>
              (rcases h with ⟨h0, _⟩ | ⟨_, ht⟩ | ⟨_, _, hR⟩
               · dsimp [embInt4] at h0; omega
               · dsimp [embInt4] at ht; omega
               · rcases hR with ⟨hlt, _, _⟩; dsimp [embInt4, hiV] at hlt; omega)
        · rintro (rfl | rfl)
          · refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ hj), Or.inr ?_⟩
            exact Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              by simpa [embInt4] using (cycleInterior_iff_lo_hi σ j j).mpr (Or.inl rfl)⟩)
          · refine ⟨Finset.mem_union_left _ (Finset.mem_image_of_mem _ (hS_symm j hj)), Or.inr ?_⟩
            have hrel : cycleInterior m σ (loV m (σ.symm j)) (hiV m j) :=
              (cycleInterior_iff_lo_hi σ (σ.symm j) j).mpr (Or.inr (Equiv.apply_symm_apply σ j).symm)
            exact Or.inr (Or.inr ⟨⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              ⟨by dsimp [embInt4]; omega, by dsimp [embInt4]; omega⟩,
              by simpa [embInt4] using hrel⟩)
      rw [hnb, Finset.card_pair]
      intro h
      have heq : j = σ.symm j := loV_inj (embInt4_inj h)
      exact hσ (σ.symm j) (by rw [Equiv.apply_symm_apply, ← heq])

/-- Exact alternating `2 * m`-cycle card separation: `cycleSinglePoset m` contains `0`
2-regular `2 * m`-cards, whereas `cycleSplitPoset m` contains exactly `2`. -/
theorem cycle_degreeCardCount_separation (m : ℕ) (hm : 2 ≤ m) :
    degreeCardCount (cycleSinglePoset m).before (2 * m) (Multiset.replicate (2 * m) 2) = 0 ∧
    degreeCardCount (cycleSplitPoset m).before (2 * m) (Multiset.replicate (2 * m) 2) = 2 := by
  constructor
  · unfold degreeCardCount
    apply Finset.card_eq_zero.mpr
    apply Finset.filter_eq_empty_iff.mpr
    intro u hu hdeg
    have hucard := (Finset.mem_powersetCard.mp hu).2
    obtain ⟨S, hScard, hSclosed, _⟩ :=
      (two_regular_card_iff_closed_orbit hm (finRotate (2 * m))
        (finRotate_no_fixed (by omega)) u).mp ⟨hucard, hdeg⟩
    obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
    have hall_steps : ∀ d : ℕ, ⟨(i₀.val + d) % (2 * m), Nat.mod_lt _ (by omega)⟩ ∈ S := by
      intro d
      induction d with
      | zero => simpa [Nat.mod_eq_of_lt i₀.isLt] using hi₀
      | succ d ih =>
        have hnext := hSclosed _ ih
        convert hnext using 1
        apply Fin.ext
        rw [finRotate_val (by omega)]
        dsimp
        rw [mod_add_left_eq, add_assoc]
    have hSuniv : S = Finset.univ := by
      ext j
      simp only [Finset.mem_univ, iff_true]
      have hj := hall_steps ((j.val + 2 * m - i₀.val) % (2 * m))
      convert hj using 1
      exact Fin.ext (mod_add_sub_mod_cancel i₀.val j.val i₀.isLt j.isLt).symm
    rw [hSuniv, Finset.card_univ, Fintype.card_fin] at hScard
    omega
  · unfold degreeCardCount
    let B₀ : Finset (Fin (2 * m)) := Finset.univ.filter fun i => i.val < m
    let B₁ : Finset (Fin (2 * m)) := Finset.univ.filter fun i => m ≤ i.val
    have hB0_card : B₀.card = m := by
      have heq : B₀ = (Finset.univ : Finset (Fin m)).image (fun i => ⟨i.val, by omega⟩) := by
        ext i; simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.val, h⟩, Fin.ext rfl⟩, fun ⟨j, hj⟩ => by rw [← hj]; exact j.isLt⟩
      rw [heq, Finset.card_image_of_injective _ (fun (a b : Fin m) h =>
        Fin.ext (congrArg (Fin.val : Fin (2 * m) → ℕ) h)), Finset.card_univ, Fintype.card_fin]
    have hB1_card : B₁.card = m := by
      have heq : B₁ = (Finset.univ : Finset (Fin m)).image (fun i => ⟨m + i.val, by omega⟩) := by
        ext i; simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        exact ⟨fun h => ⟨⟨i.val - m, by omega⟩, Fin.ext (by dsimp; omega)⟩,
          fun ⟨j, hj⟩ => by rw [← hj]; dsimp; omega⟩
      rw [heq, Finset.card_image_of_injective _ (fun (a b : Fin m) h => by
        have hv := congrArg (Fin.val : Fin (2 * m) → ℕ) h; dsimp at hv; exact Fin.ext (by omega)),
        Finset.card_univ, Fintype.card_fin]
    have hB0_closed : ∀ i ∈ B₀, doubledRotation m i ∈ B₀ := by
      intro i hi
      have hlt : i.val < m := (Finset.mem_filter.mp hi).2
      simp only [B₀, Finset.mem_filter, Finset.mem_univ, true_and, doubledRotation_val hm, hlt, ↓reduceIte]
      exact Nat.mod_lt _ (by omega)
    have hB1_closed : ∀ i ∈ B₁, doubledRotation m i ∈ B₁ := by
      intro i hi
      have hge : m ≤ i.val := (Finset.mem_filter.mp hi).2
      have hnot : ¬ i.val < m := by omega
      simp only [B₁, Finset.mem_filter, Finset.mem_univ, true_and, doubledRotation_val hm, hnot, ↓reduceIte]
      omega
    let mkU : Finset (Fin (2 * m)) → Finset (Fin (4 * m + 2)) := fun S =>
      (S.image (fun i => embInt4 m (loV m i))) ∪ (S.image (fun i => embInt4 m (hiV m i)))
    have hU_ne : mkU B₀ ≠ mkU B₁ := by
      intro h
      have h0 : embInt4 m (loV m ⟨0, by omega⟩) ∈ mkU B₀ :=
        Finset.mem_union_left _ (Finset.mem_image_of_mem _ (by simp [B₀]; omega))
      rw [h] at h0
      rcases Finset.mem_union.mp h0 with h1 | h2
      · rcases Finset.mem_image.mp h1 with ⟨j, hj, hje⟩
        have hge : m ≤ j.val := (Finset.mem_filter.mp hj).2
        have hv := congrArg Fin.val (loV_inj (embInt4_inj hje)); dsimp at hv; omega
      · rcases Finset.mem_image.mp h2 with ⟨j, _, hje⟩
        have hv := congrArg Fin.val (embInt4_inj hje); dsimp [loV, hiV] at hv; omega
    suffices hset : ((Finset.univ : Finset (Fin (4 * m + 2))).powersetCard (2 * m)).filter _ =
        ({mkU B₀, mkU B₁} : Finset (Finset (Fin (4 * m + 2)))) by
      rw [hset, Finset.card_pair hU_ne]
    ext u
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      Finset.mem_insert, Finset.mem_singleton]
    change (u.card = 2 * m ∧
      u.val.map (fun a => (u.filter fun b =>
        (cyclePoset m (doubledRotation m)).before a b ∨
        (cyclePoset m (doubledRotation m)).before b a).card) = Multiset.replicate (2 * m) 2) ↔
      u = mkU B₀ ∨ u = mkU B₁
    rw [two_regular_card_iff_closed_orbit hm (doubledRotation m) (doubledRotation_no_fixed hm)]
    constructor
    · rintro ⟨S, hScard, hSclosed, rfl⟩
      by_cases hmeet0 : ∃ i ∈ S, i.val < m
      · left
        rcases hmeet0 with ⟨i₀, hi₀, hi₀lt⟩
        have hstep0 : ∀ d : ℕ, ⟨(i₀.val + d) % m, lt_trans (Nat.mod_lt _ (by omega)) (by omega)⟩ ∈ S := by
          intro d
          induction d with
          | zero => simpa [Nat.mod_eq_of_lt hi₀lt] using hi₀
          | succ d ih =>
            have hnext := hSclosed _ ih
            convert hnext using 1
            apply Fin.ext
            rw [doubledRotation_val hm]
            have hlt' : (i₀.val + d) % m < m := Nat.mod_lt _ (by omega)
            simp only [hlt', ↓reduceIte]
            rw [mod_add_left_eq, add_assoc]
        have hsub0 : B₀ ⊆ S := by
          intro j hj
          have hjlt : j.val < m := (Finset.mem_filter.mp hj).2
          have hmem := hstep0 ((j.val + m - i₀.val) % m)
          convert hmem using 1
          exact Fin.ext (mod_add_sub_mod_cancel i₀.val j.val hi₀lt hjlt).symm
        have hSeq : S = B₀ := (Finset.eq_of_subset_of_card_le hsub0 (by omega)).symm
        rw [hSeq]
      · right
        push Not at hmeet0
        obtain ⟨i₀, hi₀⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
        have hi₀ge : m ≤ i₀.val := hmeet0 i₀ hi₀
        have hstep1 : ∀ d : ℕ,
            ⟨m + (i₀.val - m + d) % m, by
              have hlt : (i₀.val - m + d) % m < m := Nat.mod_lt _ (by omega)
              omega⟩ ∈ S := by
          intro d
          induction d with
          | zero =>
            have heq : (⟨m + (i₀.val - m + 0) % m, by
                have hlt : (i₀.val - m + 0) % m < m := Nat.mod_lt _ (by omega)
                omega⟩ : Fin (2 * m)) = i₀ :=
              Fin.ext (by dsimp; rw [Nat.mod_eq_of_lt (by omega)]; omega)
            rwa [heq]
          | succ d ih =>
            have hnext := hSclosed _ ih
            convert hnext using 1
            apply Fin.ext
            rw [doubledRotation_val hm]
            have hnot : ¬ (m + (i₀.val - m + d) % m) < m := by omega
            simp only [hnot, ↓reduceIte]
            have hsubm : m + (i₀.val - m + d) % m - m = (i₀.val - m + d) % m := by omega
            rw [hsubm, mod_add_left_eq, add_assoc]
        have hsub1 : B₁ ⊆ S := by
          intro j hj
          have hjge : m ≤ j.val := (Finset.mem_filter.mp hj).2
          have hjlt := j.isLt
          have hi₀lt := i₀.isLt
          have hmem := hstep1 ((j.val - m + m - (i₀.val - m)) % m)
          convert hmem using 1
          apply Fin.ext
          dsimp
          have hcan := mod_add_sub_mod_cancel (M := m) (i₀.val - m) (j.val - m) (by omega) (by omega)
          rw [hcan]; omega
        have hSeq : S = B₁ := (Finset.eq_of_subset_of_card_le hsub1 (by omega)).symm
        rw [hSeq]
    · rintro (rfl | rfl)
      · exact ⟨B₀, hB0_card, hB0_closed, rfl⟩
      · exact ⟨B₁, hB1_card, hB1_closed, rfl⟩

/-- Exact separation at `j = 2 * m` for `cycleSinglePoset m` versus `cycleSplitPoset m`:
failure of `SameDeck` at `2 * m`, failure of `IsoOrDual`, and honest failure of
`SameFiveInvariants` (due to the antichain split at `j = 2 * m`). -/
theorem cycle_pair_not_isoOrDual_and_not_sameFiveInvariants (m : ℕ) (hm : 2 ≤ m) :
    ¬ SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before (2 * m) ∧
    ¬ IsoOrDual (cycleSinglePoset m).before (cycleSplitPoset m).before ∧
    ¬ SameFiveInvariants (cycleSinglePoset m) (cycleSplitPoset m) := by
  obtain ⟨_, hP, hQ⟩ := cycle_antichain_exact_separation m hm
  refine ⟨?_, ?_, ?_⟩
  · intro hdeck
    have heq := (sameDeck_preserves_subposet3_and_antichain_counts
      (cycleSinglePoset m).before (cycleSplitPoset m).before).1 (2 * m) hdeck
    omega
  · rintro (h | h)
    · obtain ⟨e⟩ := h
      have heq := antichainHistogram_congr e (2 * m)
      omega
    · obtain ⟨e⟩ := h
      have heq := (antichainHistogram_congr e (2 * m)).trans
        (antichainHistogram_flip (cycleSplitPoset m).before (2 * m))
      omega
  · intro hfive
    have heq := hfive.2.2.1 (2 * m)
    omega

/-- Complete all-`m` alternating-cycle higher-deck frontier theorem (`2 <= m`). -/
theorem cycle_frontier (m : ℕ) (hm : 2 ≤ m) :
    let P := cycleSinglePoset m
    let Q := cycleSplitPoset m
    let k := 2 * m
    (∀ j, j < k → SameDeck P.before Q.before j) ∧
    (∀ j, antichainHistogram Q.before j =
      antichainHistogram P.before j + (if j = k then 2 else 0)) ∧
    antichainHistogram P.before k = 2 ∧
    antichainHistogram Q.before k = 4 ∧
    degreeCardCount P.before k (Multiset.replicate k 2) = 0 ∧
    degreeCardCount Q.before k (Multiset.replicate k 2) = 2 ∧
    (∀ t, subposet3Count P.before t = subposet3Count Q.before t) ∧
    (∀ v c, intervalAction P v c = intervalAction Q v c) ∧
    ¬ SameDeck P.before Q.before k ∧
    ¬ IsoOrDual P.before Q.before ∧
    ¬ SameFiveInvariants P Q := by
  have hdeck : ∀ j, j < 2 * m → SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before j :=
    fun j hj => cycle_sameDeck_lt m hm j hj
  obtain ⟨hdiff, hP2m, hQ2m⟩ := cycle_antichain_exact_separation m hm
  obtain ⟨hdP, hdQ⟩ := cycle_degreeCardCount_separation m hm
  have hsub3 : ∀ t, subposet3Count (cycleSinglePoset m).before t =
      subposet3Count (cycleSplitPoset m).before t :=
    (sameDeck_preserves_subposet3_and_antichain_counts
      (cycleSinglePoset m).before (cycleSplitPoset m).before).2 (hdeck 3 (by omega))
  have hact := (cycle_poset_interval_abundance_and_action_exact m hm (finRotate (2 * m))
    (finRotate_no_fixed (by omega))).2
  obtain ⟨hnotDeck, hnotIso, hnotFive⟩ := cycle_pair_not_isoOrDual_and_not_sameFiveInvariants m hm
  exact ⟨hdeck, hdiff, hP2m, hQ2m, hdP, hdQ, hsub3, hact, hnotDeck, hnotIso, hnotFive⟩

/-! ## Section 6: Benincasa-Dowker Plus `k`-Deck Collision Bounds, Transfers, Master, and Audit -/

/-- Sizes `n` admitting a non-isomorphic, non-dual pair of bounded causal sets on `Fin n`
agreeing on chain histograms, interval abundances, every Benincasa-Dowker linear interval
action, full degree profiles, three-event subposet counts, and all directed induced `j`-decks
for `j <= k`. Unlike the stronger five-invariant collision set `CollisionSizes k` (`N_k`),
which additionally requires full `antichainHistogram` equality across all sizes,
`BDDeckCollisionSizes k` does not require antichain counts above `k` to agree. -/
def BDDeckCollisionSizes (k : ℕ) : Set ℕ :=
  {n | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before) (_ : DecidableRel B.before),
    (∀ j, chainHistogram A.before j = chainHistogram B.before j) ∧
    (∀ j, intervalAbundance A.before j = intervalAbundance B.before j) ∧
    (∀ v c, intervalAction A v c = intervalAction B v c) ∧
    degreeProfile A.before = degreeProfile B.before ∧
    (∀ t, subposet3Count A.before t = subposet3Count B.before t) ∧
    (∀ j ≤ k, SameDeck A.before B.before j) ∧
    ¬ IsoOrDual A.before B.before}

private def boolLe (a b : Bool) : Bool := !a || b

private def rowLe : List Bool → List Bool → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: as, b :: bs => if a == b then rowLe as bs else boolLe a b

private def matLe : List (List Bool) → List (List Bool) → Bool
  | [], _ => true
  | _ :: _, [] => false
  | r :: rs, s :: ss => if r == s then matLe rs ss else rowLe r s

private def minMat (a b : List (List Bool)) : List (List Bool) :=
  if matLe a b then a else b

private def insInsert (x : List (List Bool)) :
    List (List (List Bool)) → List (List (List Bool))
  | [] => [x]
  | y :: ys => if matLe x y then x :: y :: ys else y :: insInsert x ys

private def insSort : List (List (List Bool)) → List (List (List Bool))
  | [] => []
  | x :: xs => insInsert x (insSort xs)

private theorem insInsert_perm (x : List (List Bool)) (ys : List (List (List Bool))) :
    (insInsert x ys).Perm (x :: ys) := by
  induction ys with
  | nil => exact List.Perm.refl _
  | cons y ys ih =>
    unfold insInsert
    split_ifs
    · exact List.Perm.refl _
    · exact (List.Perm.cons y ih).trans (List.Perm.swap x y ys)

private theorem insSort_perm (xs : List (List (List Bool))) :
    (insSort xs).Perm xs := by
  induction xs with
  | nil => exact List.Perm.refl _
  | cons x xs ih =>
    exact (insInsert_perm x (insSort xs)).trans (List.Perm.cons x ih)

private def smallPerms {α : Type*} : List α → List (List α)
  | [] => [[]]
  | [a] => [[a]]
  | [a, b] => [[a, b], [b, a]]
  | [a, b, c] => [[a, b, c], [a, c, b], [b, a, c], [b, c, a], [c, a, b], [c, b, a]]
  | l => [l]

private theorem smallPerms_perm {α : Type*} (l : List α) :
    ∀ l' ∈ smallPerms l, l'.Perm l := by
  rcases l with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, tl⟩⟩⟩⟩
  · intro l' hl'; simp only [smallPerms, List.mem_singleton] at hl'; subst hl'; exact List.Perm.refl _
  · intro l' hl'; simp only [smallPerms, List.mem_singleton] at hl'; subst hl'; exact List.Perm.refl _
  · intro l' hl'
    simp only [smallPerms, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl
    · exact List.Perm.refl _
    · exact List.Perm.swap a b []
  · intro l' hl'
    simp only [smallPerms, List.mem_cons, List.not_mem_nil, or_false] at hl'
    rcases hl' with rfl | rfl | rfl | rfl | rfl | rfl
    · exact List.Perm.refl _
    · exact List.Perm.cons a (List.Perm.swap b c [])
    · exact List.Perm.swap a b [c]
    · exact (List.Perm.cons b (List.Perm.swap a c [])).trans (List.Perm.swap a b [c])
    · exact (List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c []))
    · exact (List.Perm.cons c (List.Perm.swap a b [])).trans
        ((List.Perm.swap a c [b]).trans (List.Perm.cons a (List.Perm.swap b c [])))
  · intro l' hl'; simp only [smallPerms, List.mem_singleton] at hl'; subst hl'; exact List.Perm.refl _

private def smallDeckKey {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (l : List (Fin n)) :
    List (List Bool) :=
  ((smallPerms l).map (cardMatrix r)).foldl minMat (cardMatrix r l)

private theorem smallDeckKey_attained {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (l : List (Fin n)) :
    ∃ l', l'.Perm l ∧ cardMatrix r l' = smallDeckKey r l := by
  have hfold : ∀ (xs : List (List (List Bool))) (acc : List (List Bool)),
      (∃ l', l'.Perm l ∧ cardMatrix r l' = acc) →
      (∀ M ∈ xs, ∃ l', l'.Perm l ∧ cardMatrix r l' = M) →
      ∃ l', l'.Perm l ∧ cardMatrix r l' = xs.foldl minMat acc := by
    intro xs
    induction xs with
    | nil => intro acc hacc _; exact hacc
    | cons hd tl ih =>
      intro acc hacc hall
      apply ih (minMat acc hd)
      · unfold minMat
        split_ifs
        · exact hacc
        · exact hall hd (by simp)
      · intro M hM; exact hall M (List.mem_cons_of_mem hd hM)
  apply hfold ((smallPerms l).map (cardMatrix r)) (cardMatrix r l)
  · exact ⟨l, List.Perm.refl l, rfl⟩
  · intro M hM
    rcases List.mem_map.mp hM with ⟨l', hl', rfl⟩
    exact ⟨l', smallPerms_perm l l' hl', rfl⟩

private theorem sameDeck_of_smallDeckKey_insSort {n k : ℕ}
    (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s]
    (h : insSort ((eventCards n k).map (smallDeckKey r)) =
         insSort ((eventCards n k).map (smallDeckKey s))) :
    SameDeck r s k := by
  choose f hf ef using smallDeckKey_attained r
  choose g hg eg using smallDeckKey_attained s
  refine ⟨f, g, hf, hg, ?_⟩
  have hperm : ((eventCards n k).map (smallDeckKey r)).Perm
      ((eventCards n k).map (smallDeckKey s)) :=
    (insSort_perm _).symm.trans (by rw [h]; exact insSort_perm _)
  simpa only [ef, eg] using hperm

private theorem P8a_P8b_sameDeck_le_three :
    ∀ j ≤ 3, SameDeck P8a.before P8b.before j := by
  intro j hj
  rcases j with _ | _ | _ | _ | k
  · exact sameDeck_of_smallDeckKey_insSort P8a.before P8b.before rfl
  · exact sameDeck_of_smallDeckKey_insSort P8a.before P8b.before rfl
  · exact sameDeck_of_smallDeckKey_insSort P8a.before P8b.before rfl
  · exact sameDeck_of_smallDeckKey_insSort P8a.before P8b.before rfl
  · omega

/-- Exact `k = 3` minimum `sInf (BDDeckCollisionSizes 3) = 8` (witnessed by `P8a` versus `P8b`),
inherited `8 <=` floor for every `k`, and linear all-`k` upper bounds on Benincasa-Dowker plus
`k`-deck collision sizes (`sInf (BDDeckCollisionSizes (2 * m - 1)) <= 4 * m + 2` for every
`m >= 2`, hence `<= 2 * k + 4` for odd `k >= 3` and `<= 2 * k + 6` for even `k >= 4`).
Exact minima of `BDDeckCollisionSizes k` for `k >= 4` and of the stronger five-invariant
threshold `CollisionSizes k` (`N_k`) for `k >= 6` remain open. -/
theorem bd_deck_collision_size_bounds :
    (∀ k n, n ∈ BDDeckCollisionSizes k → 8 ≤ n) ∧
    (8 ∈ BDDeckCollisionSizes 3 ∧ sInf (BDDeckCollisionSizes 3) = 8) ∧
    (∀ m, 2 ≤ m →
      4 * m + 2 ∈ BDDeckCollisionSizes (2 * m - 1) ∧
      8 ≤ sInf (BDDeckCollisionSizes (2 * m - 1)) ∧
      sInf (BDDeckCollisionSizes (2 * m - 1)) ≤ 4 * m + 2) ∧
    (∀ k, 3 ≤ k →
      8 ≤ sInf (BDDeckCollisionSizes k) ∧
      sInf (BDDeckCollisionSizes k) ≤ if k % 2 = 1 then 2 * k + 4 else 2 * k + 6) := by
  have hfloor : ∀ k n, n ∈ BDDeckCollisionSizes k → 8 ≤ n := by
    rintro k n ⟨A, B, _, _, hch, hiv, _, hdeg, _, _, hne⟩
    by_contra hlt
    exact hne (Or.inl (bounded_le_seven_unique_strict_iso (by omega) A B hch hiv hdeg))
  have h8 : 8 ∈ BDDeckCollisionSizes 3 := by
    refine ⟨P8a, P8b, inferInstance, inferInstance,
      fun j => by rw [P8a_chainHistogram j, P8b_chainHistogram j],
      fun j => by rw [P8a_intervalAbundance j, P8b_intervalAbundance j],
      fun v c => ?_, P8_degreeProfile_eq,
      fun t => by rw [P8a_subposet3Count t, P8b_subposet3Count t],
      P8a_P8b_sameDeck_le_three, P8_not_isoOrDual⟩
    unfold intervalAction
    apply congrArg (v * (8 : ℕ) + ·)
    apply Finset.sum_congr rfl
    intro j _
    rw [P8a_intervalAbundance j, P8b_intervalAbundance j]
  have hsInf3 : sInf (BDDeckCollisionSizes 3) = 8 :=
    le_antisymm (Nat.sInf_le h8) (hfloor 3 _ (Nat.sInf_mem ⟨8, h8⟩))
  have hmem_m : ∀ m, 2 ≤ m → 4 * m + 2 ∈ BDDeckCollisionSizes (2 * m - 1) := by
    intro m hm
    have hfront := cycle_frontier m hm
    refine ⟨cycleSinglePoset m, cycleSplitPoset m, inferInstance, inferInstance,
      ?_, ?_, hfront.2.2.2.2.2.2.2.1, ?_, hfront.2.2.2.2.2.2.1, ?_, hfront.2.2.2.2.2.2.2.2.2.1⟩
    · intro j
      rw [cycle_poset_chain_histogram_exact m (finRotate (2 * m)) (finRotate_no_fixed (by omega)) j,
          cycle_poset_chain_histogram_exact m (doubledRotation m) (doubledRotation_no_fixed hm) j]
    · intro j
      rw [(cycle_poset_interval_abundance_and_action_exact m hm (finRotate (2 * m))
            (finRotate_no_fixed (by omega))).1 j,
          (cycle_poset_interval_abundance_and_action_exact m hm (doubledRotation m)
            (doubledRotation_no_fixed hm)).1 j]
    · rw [cycle_poset_degree_profile_exact m (finRotate (2 * m)) (finRotate_no_fixed (by omega)),
          cycle_poset_degree_profile_exact m (doubledRotation m) (doubledRotation_no_fixed hm)]
    · intro j hj
      exact hfront.1 j (by omega)
  refine ⟨hfloor, ⟨h8, hsInf3⟩, fun m hm => ?_, fun k hk => ?_⟩
  · have hmem := hmem_m m hm
    exact ⟨hmem, hfloor _ _ (Nat.sInf_mem ⟨4 * m + 2, hmem⟩), Nat.sInf_le hmem⟩
  · by_cases hodd : k % 2 = 1
    · simp only [hodd, ↓reduceIte]
      let m := (k + 1) / 2
      have hm : 2 ≤ m := by omega
      have hk_eq : 2 * m - 1 = k := by omega
      have hsz : 4 * m + 2 = 2 * k + 4 := by omega
      have hmem : 2 * k + 4 ∈ BDDeckCollisionSizes k := by
        rw [← hsz, ← hk_eq]; exact hmem_m m hm
      exact ⟨hfloor _ _ (Nat.sInf_mem ⟨2 * k + 4, hmem⟩), Nat.sInf_le hmem⟩
    · simp only [hodd, ↓reduceIte]
      let m := k / 2 + 1
      have hm : 2 ≤ m := by omega
      have hsz : 4 * m + 2 = 2 * k + 6 := by omega
      have hmem0 := hmem_m m hm
      have hmem : 2 * k + 6 ∈ BDDeckCollisionSizes k := by
        rw [← hsz]
        rcases hmem0 with ⟨A, B, dA, dB, h1, h2, h3, h4, h5, h6, h7⟩
        exact ⟨A, B, dA, dB, h1, h2, h3, h4, h5, fun j hj => h6 j (by omega), h7⟩
      exact ⟨hfloor _ _ (Nat.sInf_mem ⟨2 * k + 6, hmem⟩), Nat.sInf_le hmem⟩

private def cyclePairPoset (m : ℕ) : Bool → BoundedCausalSet (Fin (4 * m + 2))
  | true => cycleSinglePoset m
  | false => cycleSplitPoset m

private instance cyclePairPoset_decidable (m : ℕ) (b : Bool) :
    DecidableRel (cyclePairPoset m b).before := by
  cases b <;> dsimp [cyclePairPoset] <;> infer_instance

/-- Type of the combined lower observable tuple on `Fin (4 * m + 2)`:
every Benincasa-Dowker linear interval action, the full chain histogram, the full degree
profile, all three-event induced subposet counts, and the canonical directed key-multiplicity
deck for every card size `j < 2 * m`. -/
abbrev CycleLowerObservableType (m : ℕ) : Type :=
  (ℝ → (ℕ → ℝ) → ℝ) × (ℕ → ℕ) × Multiset (ℕ × ℕ) × (Subposet3 → ℕ) ×
    (∀ j : ℕ, j < 2 * m → List (List Bool) → ℕ)

/-- Observable tuple combining all Benincasa-Dowker interval actions, chain histograms,
degree profiles, three-event subposet counts, and canonical `< 2 * m`-deck key counts. -/
def cycleLowerObservable (m : ℕ) (b : Bool) : CycleLowerObservableType m :=
  (intervalAction (cyclePairPoset m b),
   chainHistogram (cyclePairPoset m b).before,
   degreeProfile (cyclePairPoset m b).before,
   subposet3Count (cyclePairPoset m b).before,
   fun j _ K => keyCount (cyclePairPoset m b).before j K)

/-- No readout on the combined Benincasa-Dowker interval action, chain histogram, degree
profile, three-event subposet counts, and full directed `< 2 * m` canonical key-multiplicity
deck can decide either the `2 * m`-antichain separation (`2` versus `4`) or the `2`-regular
`2 * m`-card separation (`0` versus `2`) between `cycleSinglePoset m` and
`cycleSplitPoset m`. -/
theorem no_bd_action_and_lower_deck_readout_of_cycle_split (m : ℕ) (hm : 2 ≤ m) :
    (¬ ∃ f : CycleLowerObservableType m → Prop,
      ∀ b : Bool, f (cycleLowerObservable m b) ↔
        antichainHistogram (cyclePairPoset m b).before (2 * m) = 2) ∧
    (¬ ∃ f : CycleLowerObservableType m → Prop,
      ∀ b : Bool, f (cycleLowerObservable m b) ↔
        degreeCardCount (cyclePairPoset m b).before (2 * m) (Multiset.replicate (2 * m) 2) = 0) := by
  have hfront := cycle_frontier m hm
  have hobs : cycleLowerObservable m true = cycleLowerObservable m false := by
    unfold cycleLowerObservable
    refine Prod.ext (funext fun v => funext fun c => hfront.2.2.2.2.2.2.2.1 v c)
      (Prod.ext (funext fun j => ?_)
        (Prod.ext ?_ (Prod.ext (funext fun t => hfront.2.2.2.2.2.2.1 t)
          (funext fun j => funext fun hj => funext fun K => cycle_keyCount_lt m hm j hj K))))
    · change chainHistogram (cycleSinglePoset m).before j = chainHistogram (cycleSplitPoset m).before j
      rw [cycle_poset_chain_histogram_exact m (finRotate (2 * m)) (finRotate_no_fixed (by omega)) j,
          cycle_poset_chain_histogram_exact m (doubledRotation m) (doubledRotation_no_fixed hm) j]
    · change degreeProfile (cycleSinglePoset m).before = degreeProfile (cycleSplitPoset m).before
      rw [cycle_poset_degree_profile_exact m (finRotate (2 * m)) (finRotate_no_fixed (by omega)),
          cycle_poset_degree_profile_exact m (doubledRotation m) (doubledRotation_no_fixed hm)]
  exact ⟨no_readout_of_fiber_split (x := true) (y := false) hobs
      hfront.2.2.1 (fun h => (by decide : (4 : ℕ) ≠ 2) (hfront.2.2.2.1.symm.trans h)),
    no_readout_of_fiber_split (x := true) (y := false) hobs
      hfront.2.2.2.2.1 (fun h => (by decide : (2 : ℕ) ≠ 0) (hfront.2.2.2.2.2.1.symm.trans h))⟩

/-- Vertices of a `2 * m`-element probe card funded at or above unit threshold
(`1 ≤ E.allocation i`) under the budgeted envelope `E`. -/
noncomputable def fundedCycleLevels (m : ℕ) (E : BudgetedEnvelope (Fin (2 * m))) :
    Finset (Fin (2 * m)) := by
  classical
  exact Finset.univ.filter (fun i => 1 ≤ E.allocation i)

/-- Pricing the unlabeled higher-deck separation threshold via genuine budget-to-deck coupling:
whenever total budget falls strictly below `2 * m`, the unit-funded probe set
`fundedCycleLevels m E` has cardinality strictly below `2 * m`, which directly forces
`SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before (fundedCycleLevels m E).card`
(and at every size `j ≤ (fundedCycleLevels m E).card`), forcing every relabeling-invariant
induced-card predicate `P` at size `(fundedCycleLevels m E).card` to agree identically between
`cycleSinglePoset m` and `cycleSplitPoset m`, whereas the full `2 * m`-deck splits. This lower
bound governs unlabeled induced-card decks and unit-per-vertex `2 * m`-card funding, not
named-vertex index comparisons (for example `2 ≺ 5` distinguishes the labeled orders at `m = 2`). -/
theorem cycle_higher_deck_probe_budget_price (m : ℕ) (hm : 2 ≤ m)
    (E : BudgetedEnvelope (Fin (2 * m))) (shortfall : E.budget < (2 * m : ℝ)) :
    (fundedCycleLevels m E).card < 2 * m ∧
    SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before (fundedCycleLevels m E).card ∧
    (∀ j ≤ (fundedCycleLevels m E).card,
      SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before j) ∧
    (∀ (P : List (List Bool) → Bool),
      (∀ (q : Fin (4 * m + 2) → Fin (4 * m + 2) → Prop) [DecidableRel q]
        (l l' : List (Fin (4 * m + 2))),
        l.Perm l' → P (cardMatrix q l) = P (cardMatrix q l')) →
      (eventCards (4 * m + 2) (fundedCycleLevels m E).card).countP
        (fun l => P (cardMatrix (cycleSinglePoset m).before l)) =
      (eventCards (4 * m + 2) (fundedCycleLevels m E).card).countP
        (fun l => P (cardMatrix (cycleSplitPoset m).before l))) ∧
    ¬ SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before (2 * m) := by
  classical
  have hfront := cycle_frontier m hm
  have hsum : (∑ _i : Fin (2 * m), (1 : ℝ)) = (2 * m : ℝ) := by
    simp [Finset.sum_const, nsmul_eq_mul]
  obtain ⟨i, hi⟩ := no_universal_escape E (fun _ => (1 : ℝ)) (hsum ▸ shortfall)
  have hiNot : i ∉ fundedCycleLevels m E := by
    simp only [fundedCycleLevels, Finset.mem_filter, Finset.mem_univ, true_and]
    exact not_le.mpr hi
  have hss : fundedCycleLevels m E ⊂ (Finset.univ : Finset (Fin (2 * m))) :=
    Finset.ssubset_iff_subset_ne.mpr
      ⟨Finset.subset_univ _, fun hEq => hiNot (hEq ▸ Finset.mem_univ i)⟩
  have hcardLt : (fundedCycleLevels m E).card < 2 * m := by
    simpa [Finset.card_univ, Fintype.card_fin] using Finset.card_lt_card hss
  have hSameFunded :
      SameDeck (cycleSinglePoset m).before (cycleSplitPoset m).before (fundedCycleLevels m E).card :=
    hfront.1 (fundedCycleLevels m E).card hcardLt
  exact ⟨hcardLt, hSameFunded,
    fun j hj => hfront.1 j (lt_of_le_of_lt hj hcardLt),
    fun P hinv => same_deck_preserves_induced_counts _ _ hSameFunded P hinv,
    hfront.2.2.2.2.2.2.2.2.1⟩

/-- Certified cross-layer constraint transfers for the universal higher-deck causal
set frontier. -/
def wave15CausalHigherDeckTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W15CHD.ACTION_READOUT"
      .r2_causalRole .informationalQuantumSubstrate
      ``no_readout_of_fiber_split ``no_bd_action_and_lower_deck_readout_of_cycle_split .forbids
      ["recovering either the 2m-antichain split or the 2-regular 2m-card split from Benincasa-Dowker actions, chains, degrees, 3-subposets, and all < 2m canonical key decks"]
      "Both alternating-cycle posets share every interval action, chain count, degree pair, 3-subposet count, and < 2m canonical key multiplicity."
      "Observables resolving 2m-element cards or global cycle homology."
      "Bounded alternating-cycle causal sets on 4m + 2 events for all m >= 2."
  , ConstraintTransfer.ofNames "XFER.W15CHD.SUBPOSET3_DECK"
      .informationalQuantumSubstrate .r2_causalRole
      ``same_deck_preserves_induced_counts ``sameDeck_preserves_subposet3_and_antichain_counts .shapes
      ["a 3-subposet bin count or k-antichain discrepancy under matching directed 3-decks or k-decks"]
      "Relabeling-invariant matrix predicates force equal antichain and subposet3Count bins from SameDeck on any finite directed relation; interpreting the 5 bins as strict-poset isomorphism classes applies on finite strict posets."
      "Higher-order global invariants above the matched deck size k, and non-poset directed 3-cycles sharing the 3-edge bin."
      "Finite directed relations on Fin n with decidable adjacency (strict-poset bin interpretation on finite strict posets)."
  , ConstraintTransfer.ofNames "XFER.W15CHD.DUAL_SEPARATION"
      .r2_causalRole .informationalQuantumSubstrate
      ``antichainHistogram_congr ``cycle_pair_not_isoOrDual_and_not_sameFiveInvariants .forbids
      ["order isomorphism, time-reversal duality, or SameFiveInvariants between single and split cycles"]
      "Antichain invariance under isomorphism and time-reversal turns the 2 vs 4 split at 2m into strict separation."
      "Alternative collision families preserving full antichain equality for k >= 6."
      "Single 4m-cycle versus split pair of 2m-cycles bounded on Fin (4m + 2) for m >= 2."
  , ConstraintTransfer.ofNames "XFER.W15CHD.BUDGET_SEPARATION"
      .r4_regulatoryTarget .informationalQuantumSubstrate
      ``no_universal_escape ``cycle_higher_deck_probe_budget_price .prices
      ["separating cycleSinglePoset m from cycleSplitPoset m on the unit-funded probe deck of size (fundedCycleLevels m E).card when total budget < 2m"]
      "Budget < 2m forces (fundedCycleLevels m E).card < 2m, which directly forces SameDeck and identical relabeling-invariant induced-card statistics between cycleSinglePoset m and cycleSplitPoset m at size (fundedCycleLevels m E).card, whereas the full 2m-deck splits."
      "Labeled-vertex index comparisons (such as comparing fixed indices 2 and 5 at m = 2) or adaptive/randomized probe schedules beyond static unit-threshold envelopes on a 2m-card."
      "Unlabeled induced-card decks on cycleSinglePoset m vs cycleSplitPoset m coupled via fundedCycleLevels m E to finite-budget allocations over Fin (2m)."
  , ConstraintTransfer.ofNames "XFER.W15CHD.COLLISION_FLOOR"
      .informationalQuantumSubstrate .r2_causalRole
      ``bounded_le_seven_unique_strict_iso ``bd_deck_collision_size_bounds .leavesOpen
      ["a Benincasa-Dowker plus k-deck collision below the inherited 8-event uniqueness threshold"]
      "Strict uniqueness on <= 7 events floors BDDeckCollisionSizes k at 8, P8a vs P8b achieves exact sInf (BDDeckCollisionSizes 3) = 8, and alternating cycles cap BDDeckCollisionSizes k linearly at 2k + 4 / 2k + 6."
      "Exact minima of BDDeckCollisionSizes k for k >= 4 between 8 and 2k + 4 / 2k + 6, and exact minima of the stronger five-invariant CollisionSizes k (N_k, which also requires full antichain equality) for k >= 6."
      "Bounded finite causal sets matching all Benincasa-Dowker actions, chains, degrees, 3-subposets, and <= k-decks (distinct from full-antichain CollisionSizes k)."
  , ConstraintTransfer.ofNames "XFER.W15CHD.ACTION_CONGRUENCE"
      .informationalQuantumSubstrate .r2_causalRole
      ``intervalAbundance_addBounds_lt ``cycle_poset_interval_abundance_and_action_exact .shapes
      ["any dimension-dependent Benincasa-Dowker action divergence between fixed-point-free cycle wirings"]
      "Exact interval abundances N_0 = 8m, N_2 = 4m, N_{4m} = 1 force identical linear interval actions for every coefficient vector."
      "Non-interval observables such as global antichain counts at 2m."
      "Bounded alternating-cycle posets with height-two interior (four-event maximal chains) and fixed-point-free permutation sigma for m >= 2."
  , ConstraintTransfer.ofNames "XFER.W15CHD.CHAIN_POLYNOMIAL"
      .informationalQuantumSubstrate .r2_causalRole
      ``chainHistogram_addBounds_three ``cycle_poset_chain_histogram_exact .shapes
      ["any chain-histogram divergence across fixed-point-free alternating-cycle wirings"]
      "Bounding a height-two regular interior forces the exact five-bin chain polynomial (1+X)^2(1+4mX+4mX^2)."
      "Structural separation of cycle decompositions of the permutation sigma."
      "Bounded alternating-cycle causal sets cyclePoset m sigma with height-two interior and fixed-point-free sigma."
  ]

/-- Transfer-matrix Cayley-Hamilton and Lucas identities instantiated over all `Type`-level
commutative rings, together with both combinatorial trace bridges (the three-variable bipartite
induced-subgraph enumerator over any commutative ring `R` and the Lucas antichain generating
polynomial over `Polynomial ℤ`). -/
def TransferMatrixFrontier : Prop :=
  (∀ (R : Type) [CommRing R] (A : Matrix (Fin 2) (Fin 2) R) (m : ℕ),
    (A ^ m).trace ^ 2 - (A ^ (2 * m)).trace = 2 * A.det ^ m) ∧
  (∀ (R : Type) [CommRing R] (x_b x_t y : R),
    (bipartiteTransferMatrix x_b x_t y).det = x_b * x_t * (1 - y) ^ 2) ∧
  (∀ (R : Type) [CommRing R] (x_b x_t y : R) (m : ℕ),
    ((bipartiteTransferMatrix x_b x_t y) ^ m).trace ^ 2 -
      ((bipartiteTransferMatrix x_b x_t y) ^ (2 * m)).trace =
      2 * x_b ^ m * x_t ^ m * (1 - y) ^ (2 * m)) ∧
  (∀ (R : Type) [CommRing R] (x : R),
    (lucasTransferMatrix x).det = -x) ∧
  (∀ (R : Type) [CommRing R] (x : R) (m : ℕ),
    ((lucasTransferMatrix x) ^ (2 * m)).trace ^ 2 -
      ((lucasTransferMatrix x) ^ (4 * m)).trace =
      2 * x ^ (2 * m)) ∧
  (type_of% lucas_trace_eq_antichainPoly) ∧
  (type_of% cycle_antichain_poly_difference) ∧
  (∀ (R : Type) [CommRing R] (L : ℕ), 2 ≤ L → ∀ (x_b x_t y : R),
    ((bipartiteTransferMatrix x_b x_t y) ^ L).trace = bipartiteCycleSum L x_b x_t y) ∧
  (∀ (R : Type) [CommRing R] (m : ℕ), 2 ≤ m → ∀ (x_b x_t y : R),
    bipartiteSubgraphSum (m := m) (doubledRotation m) x_b x_t y -
      bipartiteSubgraphSum (m := m) (finRotate (2 * m)) x_b x_t y =
      2 * x_b ^ m * x_t ^ m * (1 - y) ^ (2 * m))

/-- Global observable agreement and universal directed deck equality machinery. -/
def UniversalHigherDeckFrontier : Prop :=
  (type_of% cycle_poset_interval_abundance_and_action_exact) ∧
  (type_of% cycle_poset_chain_histogram_exact) ∧
  (type_of% cycle_poset_degree_profile_exact) ∧
  (type_of% @sameDeck_of_counts) ∧
  (type_of% @sameDeck_of_keyCounts) ∧
  (type_of% @sameDeck_preserves_subposet3_and_antichain_counts) ∧
  (type_of% @keyCount_eq_of_connected_eq) ∧
  (type_of% @sameDeck_addBounds) ∧
  (type_of% cycle_sameDeck_lt)

/-- Exact `j = 2 * m` separation, `cycle_frontier`, collision bounds, and transfer consequences. -/
def HigherDeckSeparationAndBoundsFrontier : Prop :=
  (type_of% cycle_antichain_exact_separation) ∧
  (type_of% cycle_degreeCardCount_separation) ∧
  (type_of% cycle_pair_not_isoOrDual_and_not_sameFiveInvariants) ∧
  (type_of% cycle_frontier) ∧
  (type_of% bd_deck_collision_size_bounds) ∧
  (type_of% no_bd_action_and_lower_deck_readout_of_cycle_split) ∧
  (type_of% cycle_higher_deck_probe_budget_price)

/-- Auto-generated Lean simplifier congruence and equational lemmas bundled separately from the
core mathematical theorems so `masterCoverExempt := []` remains empty. -/
private def Wave15AutoGeneratedCongrLemmas : Prop :=
  type_of% @DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.antichainHistogram.congr_simp.{0} ∧
  type_of% @DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.chainWords.eq_def.{0} ∧
  type_of% @deckKey.congr_simp ∧
  type_of% @cardKey.congr_simp ∧
  type_of% @keyCount.congr_simp ∧
  type_of% @antichainPoly.congr_simp

/-- Master theorem packaging the complete universal higher-deck causal set
frontier, transfer-matrix Cayley-Hamilton and Lucas identities, three-variable bipartite
combinatorial enumerator bridge, sharp `k = 3` minimum and linear Benincasa-Dowker plus
`k`-deck collision bounds, and certified transfer atlas. -/
theorem wave15_causal_set_universal_higher_deck_master :
    TransferMatrixFrontier ∧
    UniversalHigherDeckFrontier ∧
    HigherDeckSeparationAndBoundsFrontier ∧
    ConstraintTransfer.CatalogOk "XFER.W15CHD." 7 wave15CausalHigherDeckTransfers ∧
    Wave15AutoGeneratedCongrLemmas :=
  ⟨⟨fun _ _ => matrix_two_trace_double,
    fun _ _ => bipartiteTransferMatrix_det,
    fun _ _ => bipartite_transfer_trace_identity,
    fun _ _ => lucasTransferMatrix_det,
    fun _ _ => lucas_transfer_trace_identity,
    lucas_trace_eq_antichainPoly,
    cycle_antichain_poly_difference,
    fun _ _ => bipartite_trace_eq_bipartiteCycleSum,
    fun _ _ => cycle_bipartite_subgraph_sum_difference⟩,
   ⟨cycle_poset_interval_abundance_and_action_exact,
    cycle_poset_chain_histogram_exact,
    cycle_poset_degree_profile_exact,
    @sameDeck_of_counts,
    @sameDeck_of_keyCounts,
    @sameDeck_preserves_subposet3_and_antichain_counts,
    @keyCount_eq_of_connected_eq,
    @sameDeck_addBounds,
    cycle_sameDeck_lt⟩,
   ⟨cycle_antichain_exact_separation,
    cycle_degreeCardCount_separation,
    cycle_pair_not_isoOrDual_and_not_sameFiveInvariants,
    cycle_frontier,
    bd_deck_collision_size_bounds,
    no_bd_action_and_lower_deck_readout_of_cycle_split,
    cycle_higher_deck_probe_budget_price⟩,
   ConstraintTransfer.catalogOk_of_bool (by decide +kernel),
   ⟨@DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.antichainHistogram.congr_simp.{0},
    @DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness.chainWords.eq_def.{0},
    @deckKey.congr_simp,
    @cardKey.congr_simp,
    @keyCount.congr_simp,
    @antichainPoly.congr_simp⟩⟩

#ddf_witness wave15_causal_set_universal_higher_deck_master :
    (∀ j < 4, SameDeck (cycleSinglePoset 2).before (cycleSplitPoset 2).before j) ∧
    antichainHistogram (cycleSinglePoset 2).before 4 = 2 ∧
    antichainHistogram (cycleSplitPoset 2).before 4 = 4 ∧
    degreeCardCount (cycleSinglePoset 2).before 4 (Multiset.replicate 4 2) = 0 ∧
    degreeCardCount (cycleSplitPoset 2).before 4 (Multiset.replicate 4 2) = 2 ∧
    sInf (BDDeckCollisionSizes 3) = 8 ∧
    10 ∈ BDDeckCollisionSizes 3 ∧
    14 ∈ BDDeckCollisionSizes 5 ∧
    ¬ SameFiveInvariants (cycleSinglePoset 2) (cycleSplitPoset 2) := by
  obtain ⟨_, _, sep, _, _⟩ := wave15_causal_set_universal_higher_deck_master
  have h2 := sep.2.2.2.1 2 (by omega)
  have hb := sep.2.2.2.2.1
  exact ⟨h2.1, h2.2.2.1, h2.2.2.2.1, h2.2.2.2.2.1, h2.2.2.2.2.2.1,
    hb.2.1.2, (hb.2.2.1 2 (by omega)).1, (hb.2.2.1 3 (by omega)).1, h2.2.2.2.2.2.2.2.2.2.2⟩

end DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck

open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalSetUniversalHigherDeck
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
  (chainWords_empty_above)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
  (antichainHistogram_flip chainHistogram_addBounds_two)
open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Causal-Set Universal Higher-Deck Indistinguishability"
  master := some ``wave15_causal_set_universal_higher_deck_master
  requireMasterWitness := true
  requireMasterCoversPublic := true
  masterCoverExempt := []
  nonVacuousExempt := []
  bridgeIdPrefix := "XFER.W15CHD."
  transfers := AuditTransfer.ofList wave15CausalHigherDeckTransfers
  expectedTransferCount := some 7
  requireAllFourKinds := true
  requireImportedSources := true
  requireLocalTargets := true
  requireUniqueTargets := true
  reachabilityMode := .directPruned
  auditNonVacuous := true
  auditPrivateTheorems := true
  checkAllLocalStructures := true
  extraCouplings := [
    (``antichainHistogram_flip, ``cycle_pair_not_isoOrDual_and_not_sameFiveInvariants),
    (``chainHistogram_addBounds_two, ``cycle_poset_chain_histogram_exact),
    (``chainWords_empty_above, ``cycle_poset_chain_histogram_exact)]
}
