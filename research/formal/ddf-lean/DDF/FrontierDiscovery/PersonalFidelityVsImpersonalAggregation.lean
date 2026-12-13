import Mathlib.Tactic
import DDF.Foundations.ModalAndOntology
import DDF.FrontierDiscovery.HallMarriageNonFungibleAllocationBoundary

/-!
# Personal Fidelity vs. Impersonal Aggregate Value-Principles

This module formalizes the exact mathematical separator between impersonal
permutation-invariant aggregate objectives (such as utilitarian totals, averages,
multiplicative Nash welfare, Gini-adjusted welfare, Rawlsian maximin, power sums,
pairwise relational complexity, and arbitrary multiset-factored cosmic-order
invariants) and non-fungible recipient-indexed fidelity.

## Main Results

1. **Exact Multiset Factorization (`permutationInvariant_iff_factors_through_multiset`,
   `permutationInvariantMap_iff_exists_multiset_factor`,
   `permutationInvariant_iff_exists_ofMultiset`)**:
   A functional `F : (Fin n → ℚ) → ℚ` (and more generally any observable
   `I : (Fin n → ℚ) → α`) is permutation-invariant if and only if it depends solely
   on the unordered multiset of realized bearer goods `outcomeMultiset w`, equivalently
   if and only if it literally factors as `I w = φ (outcomeMultiset w)` (`F = ofMultiset φ`)
   for some multiset map `φ`.
2. **Canonical Impersonal Aggregates**: Total value, mean value, power sums, Nash
   product, pairwise quadratic complexity, pairwise absolute dispersion, Gini-adjusted
   welfare, Rawlsian maximin, distinct-level richness, and arbitrary multiset-factored
   functionals are all proved `PermutationInvariant`.
3. **Anonymity Indifference (`anonymous_aggregate_blind_to_victim_swap`)**:
   For every permutation-invariant aggregate functional `F`, swapping an injured
   bearer `a`'s realized allocation with a bystander `b`'s allocation preserves the
   global score identically: `F (w ∘ Equiv.swap a b) = F w`. Equal-baseline transfer
   redirection from `a` to `b` likewise leaves `F` invariant.
4. **Impossibility of Anonymous Redress Certification (`no_anonymous_functional_separates_redress`,
   `no_anonymous_invariant_separates_redress_on_fixed_budget`,
   `anonymity_impossibility_iff_two_le`)**:
   Whenever `n ≥ 2` and `a ≠ b`, no permutation-invariant scalar functional `F` (and
   no arbitrary-codomain anonymous invariant `I`, including the joint 5-tuple of total
   value, mean value, quadratic complexity, absolute dispersion, and distinct-level
   richness) together with any decision predicate `P` can certify `w a ≥ threshold`.
   The same obstruction persists for both scalar `F` and arbitrary-codomain `I` on the
   nonnegative constant-budget hyperplane `totalValue w = budget` whenever
   `0 < threshold ≤ budget`.
5. **Aggregate, Complexity, and Egalitarian Uplift Do Not Protect the Victim
   (`complexity_strictly_improves_while_victim_worsens`,
   `nash_and_diversity_improve_while_victim_worsens`,
   `egalitarian_aggregates_improve_while_victim_worsens`,
   `arbitrary_aggregate_and_complexity_with_arbitrary_victim_harm`)**:
   An explicit parameterized family of worlds `degradedVictimWorld a b floor t` (for
   every `n ≥ 2` and `a ≠ b`) strictly increases total value, mean value, pairwise
   quadratic complexity, and pairwise absolute dispersion (and, in the positive interior
   regime `0 < t < floor / 2`, also strictly increases distinct-level richness and the
   multiplicative Nash product), while strictly driving the designated injured bearer `a`
   further below the survival/redress floor `floor`. Total value and quadratic complexity
   can be made arbitrarily large simultaneously with arbitrarily severe harm to `a`.
   Separately, a two-world transition strictly improves Rawlsian maximin (`rawlsianMin`),
   Gini-adjusted egalitarian welfare (`giniAdjustedWelfare α` for every `α ≥ 0`), total
   value, and mean value while strictly lowering dispersion, yet still drops `a` strictly
   below `floor`.
6. **Recipient-Indexed Fidelity Criterion (`recipient_indexed_floor_uniquely_breaks_swap_symmetry`)**:
   Adding an explicit bearer-indexed floor `w a ≥ baseline + 1` strictly breaks
   permutation symmetry, accepts victim-directed redress while rejecting bystander
   substitution, coincides across all single-unit transfers with Hall-marriage
   `UnitRedress`, and uniquely selects `a`. A full vector of bearer floors is
   permutation-invariant if and only if all floors are uniform.

## Explicit Boundary Notes

- **Sharp population threshold (`n ≥ 2`)**: At `n = 1`, `Equiv.Perm (Fin 1)` is trivial,
  so the coordinate projection `w ↦ w 0` is permutation-invariant and certifies
  `w 0 ≥ threshold` (`singleton_world_anonymous_separates_redress`). For every nonempty
  population (`0 < n`, excluding the vacuous empty population `n = 0`), impossibility of
  anonymous scalar redress certification holds for every bearer if and only if `2 ≤ n`
  (`anonymity_impossibility_iff_two_le`).
- **Sharp fixed-budget threshold (`0 < threshold ≤ budget`)**: On the nonnegative
  constant-budget hyperplane `totalValue w = budget`, both inequalities in
  `0 < threshold ≤ budget` are exact. If `threshold ≤ 0`, every nonnegative world
  trivially meets `w a ≥ threshold` (`fixed_budget_nonpos_threshold_trivially_separable`);
  if `budget < threshold`, no nonnegative world of total `budget` can meet `w a ≥ threshold`
  (`fixed_budget_above_budget_threshold_trivially_separable`). In both boundary regimes a
  constant anonymous predicate separates trivially.
- **Scope of the impossibility**: The separator applies to every impersonal objective
  satisfying exact bearer anonymity (`F (w ∘ σ) = F w`), regardless of nonlinearity,
  inequality aversion, complexity weighting, or vector-valued tuples of anonymous
  observables. It does not restrict non-anonymous functionals that already encode
  bearer identity or explicit recipient-indexed constraints.
- **Dispersion-loving vs. egalitarian objectives**: Because `degradedVictimWorld` raises
  dispersion, it lowers `rawlsianMin`. The separate two-world witness in
  `egalitarian_aggregates_improve_while_victim_worsens` shows that inequality-averse and
  maximin impersonal aggregates (`rawlsianMin` and `giniAdjustedWelfare α` for every
  `α ≥ 0`) still allow strict aggregate improvement accompanied by harm to `a`.
- **Connection to single-use non-fungible allocation**: On single-unit transfers above
  a uniform baseline, the recipient-indexed floor `RecipientFloor a (baseline + 1)`
  matches `HallMarriageNonFungibleAllocationBoundary.UnitRedress a r` identically,
  generalizing `HallMarriageNonFungibleAllocationBoundary.total_cannot_recognize_redress`
  from two-bearer sums to arbitrary `n ≥ 2` and every permutation-invariant aggregate.
-/

namespace DDF.FrontierDiscovery.PersonalFidelityVsImpersonalAggregation

open DDF.Foundations Finset
open scoped BigOperators

section AnonymityAndMultisetFactorization

/-- An impersonal scalar aggregate functional satisfies anonymity (permutation invariance):
relabeling the `n` individual bearers leaves the global value unchanged. -/
def PermutationInvariant {n : ℕ} (F : (Fin n → ℚ) → ℚ) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → ℚ), F (w ∘ σ) = F w

/-- General permutation invariance for an observable valued in an arbitrary type `α`
(covering multi-objective tuples, empirical distributions, and spectra). -/
def PermutationInvariantMap {n : ℕ} {α : Type*} (I : (Fin n → ℚ) → α) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → ℚ), I (w ∘ σ) = I w

/-- Permutation invariance for a predicate on worlds. -/
def PermutationInvariantPred {n : ℕ} (Q : (Fin n → ℚ) → Prop) : Prop :=
  ∀ (σ : Equiv.Perm (Fin n)) (w : Fin n → ℚ), Q (w ∘ σ) ↔ Q w

/-- The anonymous unordered multiset of realized bearer goods in world `w`. -/
def outcomeMultiset {n : ℕ} (w : Fin n → ℚ) : Multiset ℚ :=
  (Finset.univ : Finset (Fin n)).val.map w

/-- Permuting bearers preserves the unordered multiset of realized goods. -/
theorem outcomeMultiset_comp_perm {n : ℕ} (σ : Equiv.Perm (Fin n)) (w : Fin n → ℚ) :
    outcomeMultiset (w ∘ σ) = outcomeMultiset w := by
  unfold outcomeMultiset
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Two worlds with identical unordered multisets of realized goods differ by a bearer
permutation. -/
theorem exists_perm_of_outcomeMultiset_eq {n : ℕ} {w₁ w₂ : Fin n → ℚ}
    (h : outcomeMultiset w₁ = outcomeMultiset w₂) :
    ∃ σ : Equiv.Perm (Fin n), w₂ ∘ σ = w₁ := by
  have count_eq (w : Fin n → ℚ) (q : ℚ) :
      (outcomeMultiset w).count q = (Finset.univ.filter fun i => w i = q).card := by
    simp only [outcomeMultiset, Multiset.count_map, Finset.card, Finset.filter_val,
      eq_comm (a := q)]
  have fiber_card (q : ℚ) :
      Fintype.card { i : Fin n // w₁ i = q } = Fintype.card { j : Fin n // w₂ j = q } := by
    rw [Fintype.card_subtype, Fintype.card_subtype, ← count_eq w₁ q, ← count_eq w₂ q, h]
  let σ : Equiv.Perm (Fin n) :=
    Equiv.ofFiberEquiv (f := w₁) (g := w₂) (fun q => Fintype.equivOfCardEq (fiber_card q))
  refine ⟨σ, funext fun i => ?_⟩
  exact Equiv.ofFiberEquiv_map (f := w₁) (g := w₂)
    (fun q => Fintype.equivOfCardEq (fiber_card q)) i

/-- Universal characterization: an arbitrary-codomain observable `I` is permutation-invariant
if and only if it depends solely on the unordered multiset of bearer outcomes. -/
theorem permutationInvariantMap_iff_factors_through_multiset {n : ℕ} {α : Type*}
    (I : (Fin n → ℚ) → α) :
    PermutationInvariantMap I ↔
      ∀ w₁ w₂ : Fin n → ℚ, outcomeMultiset w₁ = outcomeMultiset w₂ → I w₁ = I w₂ := by
  constructor
  · intro hInv w₁ w₂ hEq
    obtain ⟨σ, hσ⟩ := exists_perm_of_outcomeMultiset_eq hEq
    rw [← hσ, hInv σ w₂]
  · intro hFac σ w
    exact hFac (w ∘ σ) w (outcomeMultiset_comp_perm σ w)

/-- Scalar specialization: a functional `F : (Fin n → ℚ) → ℚ` is permutation-invariant if
and only if it factors through `outcomeMultiset`. -/
theorem permutationInvariant_iff_factors_through_multiset {n : ℕ}
    (F : (Fin n → ℚ) → ℚ) :
    PermutationInvariant F ↔
      ∀ w₁ w₂ : Fin n → ℚ, outcomeMultiset w₁ = outcomeMultiset w₂ → F w₁ = F w₂ :=
  permutationInvariantMap_iff_factors_through_multiset F

/-- Literal factorization through `outcomeMultiset`: an arbitrary-codomain observable `I`
is permutation-invariant if and only if there exists a multiset map `φ : Multiset ℚ → α`
such that `I w = φ (outcomeMultiset w)` for every world `w`. -/
theorem permutationInvariantMap_iff_exists_multiset_factor {n : ℕ} {α : Type*}
    (I : (Fin n → ℚ) → α) :
    PermutationInvariantMap I ↔
      ∃ φ : Multiset ℚ → α, ∀ w : Fin n → ℚ, I w = φ (outcomeMultiset w) := by
  letI : Nonempty α := ⟨I (fun _ => 0)⟩
  rw [permutationInvariantMap_iff_factors_through_multiset I,
    ← ModalAndOntology.factors_through_fun_iff outcomeMultiset I]
  exact exists_congr fun φ => forall_congr' fun w => eq_comm

end AnonymityAndMultisetFactorization

section CanonicalImpersonalAggregates

/-- Aggregate utilitarian total value across all bearers. -/
def totalValue {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, w i

/-- Average (mean) realized value per bearer (taking the standard rational division-by-zero
value `0` at `n = 0`). -/
def meanValue {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  totalValue w / (n : ℚ)

/-- Degree-`k` power sum across bearers (covering total value at `k = 1` and quadratic
aggregate energy at `k = 2`). -/
def powerSum {n : ℕ} (k : ℕ) (w : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, (w i) ^ k

/-- Multiplicative Nash social welfare product across bearers. -/
def nashProduct {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ∏ i : Fin n, w i

/-- Symmetry-invariant pairwise quadratic complexity (scaled population variance /
structural differentiation across all ordered bearer pairs). -/
def pairwiseQuadraticComplexity {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2

/-- Symmetry-invariant pairwise absolute dispersion (unnormalized Gini mean difference). -/
def pairwiseAbsoluteDispersion {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ∑ i : Fin n, ∑ j : Fin n, |w i - w j|

/-- Gini-adjusted welfare combining aggregate total value with an inequality penalty
proportional to pairwise absolute dispersion. -/
def giniAdjustedWelfare {n : ℕ} (α : ℚ) (w : Fin n → ℚ) : ℚ :=
  totalValue w - α * pairwiseAbsoluteDispersion w

/-- Rawlsian maximin objective: the worst-off realized welfare level in any nonempty
population (`0 < n`). -/
def rawlsianMin {n : ℕ} (hn : 0 < n) (w : Fin n → ℚ) : ℚ :=
  Finset.univ.inf' ⟨⟨0, hn⟩, Finset.mem_univ _⟩ w

/-- Structural level richness: the number of distinct realized outcome tiers across
the population. -/
def distinctLevels {n : ℕ} (w : Fin n → ℚ) : ℚ :=
  ((Finset.univ.image w).card : ℚ)

/-- Any scalar functional defined directly on the unordered multiset of bearer outcomes
(covering empirical entropy, histogram complexity, and rank-weighted scores). -/
def ofMultiset {n : ℕ} (φ : Multiset ℚ → ℚ) (w : Fin n → ℚ) : ℚ :=
  φ (outcomeMultiset w)

/-- Joint five-component impersonal cosmic-order observable combining total value,
mean value, pairwise quadratic complexity, pairwise absolute dispersion, and
distinct-level richness. -/
def cosmicOrderTuple {n : ℕ} (w : Fin n → ℚ) : ℚ × ℚ × ℚ × ℚ × ℚ :=
  (totalValue w, meanValue w, pairwiseQuadraticComplexity w,
    pairwiseAbsoluteDispersion w, distinctLevels w)

theorem totalValue_permutationInvariant {n : ℕ} :
    PermutationInvariant (@totalValue n) := by
  intro σ w
  exact Equiv.sum_comp σ w

theorem meanValue_permutationInvariant {n : ℕ} :
    PermutationInvariant (@meanValue n) := by
  intro σ w
  unfold meanValue
  rw [totalValue_permutationInvariant σ w]

theorem powerSum_permutationInvariant {n : ℕ} (k : ℕ) :
    PermutationInvariant (@powerSum n k) := by
  intro σ w
  exact Equiv.sum_comp σ (fun i => (w i) ^ k)

theorem nashProduct_permutationInvariant {n : ℕ} :
    PermutationInvariant (@nashProduct n) := by
  intro σ w
  exact Equiv.prod_comp σ w

theorem pairwiseQuadraticComplexity_permutationInvariant {n : ℕ} :
    PermutationInvariant (@pairwiseQuadraticComplexity n) := by
  intro σ w
  unfold pairwiseQuadraticComplexity
  calc
    ∑ i : Fin n, ∑ j : Fin n, (w (σ i) - w (σ j)) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, (w (σ i) - w j) ^ 2 := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Equiv.sum_comp σ (fun j => (w (σ i) - w j) ^ 2)
    _ = ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2 :=
          Equiv.sum_comp σ (fun i => ∑ j : Fin n, (w i - w j) ^ 2)

theorem pairwiseAbsoluteDispersion_permutationInvariant {n : ℕ} :
    PermutationInvariant (@pairwiseAbsoluteDispersion n) := by
  intro σ w
  unfold pairwiseAbsoluteDispersion
  calc
    ∑ i : Fin n, ∑ j : Fin n, |w (σ i) - w (σ j)|
        = ∑ i : Fin n, ∑ j : Fin n, |w (σ i) - w j| := by
            refine Finset.sum_congr rfl fun i _ => ?_
            exact Equiv.sum_comp σ (fun j => |w (σ i) - w j|)
    _ = ∑ i : Fin n, ∑ j : Fin n, |w i - w j| :=
          Equiv.sum_comp σ (fun i => ∑ j : Fin n, |w i - w j|)

theorem giniAdjustedWelfare_permutationInvariant {n : ℕ} (α : ℚ) :
    PermutationInvariant (@giniAdjustedWelfare n α) := by
  intro σ w
  unfold giniAdjustedWelfare
  rw [totalValue_permutationInvariant σ w, pairwiseAbsoluteDispersion_permutationInvariant σ w]

theorem rawlsianMin_permutationInvariant {n : ℕ} (hn : 0 < n) :
    PermutationInvariant (rawlsianMin hn) := by
  intro σ w
  unfold rawlsianMin
  apply le_antisymm
  · refine Finset.le_inf' _ _ (fun i _ => ?_)
    have h := Finset.inf'_le (w ∘ σ) (Finset.mem_univ (σ.symm i))
    simpa only [Function.comp_apply, Equiv.apply_symm_apply] using h
  · refine Finset.le_inf' _ _ (fun i _ => ?_)
    exact Finset.inf'_le w (Finset.mem_univ (σ i))

theorem distinctLevels_permutationInvariant {n : ℕ} :
    PermutationInvariant (@distinctLevels n) := by
  intro σ w
  unfold distinctLevels
  rw [Finset.image_comp, Finset.image_univ_of_surjective σ.surjective]

theorem ofMultiset_permutationInvariant {n : ℕ} (φ : Multiset ℚ → ℚ) :
    PermutationInvariant (@ofMultiset n φ) := by
  intro σ w
  unfold ofMultiset
  rw [outcomeMultiset_comp_perm]

/-- Exact characterization of scalar impersonal aggregates: `F : (Fin n → ℚ) → ℚ` is
permutation-invariant if and only if it is literally `ofMultiset φ` for some multiset
functional `φ : Multiset ℚ → ℚ`. -/
theorem permutationInvariant_iff_exists_ofMultiset {n : ℕ} (F : (Fin n → ℚ) → ℚ) :
    PermutationInvariant F ↔ ∃ φ : Multiset ℚ → ℚ, F = ofMultiset φ := by
  change PermutationInvariantMap F ↔ _
  rw [permutationInvariantMap_iff_exists_multiset_factor F]
  constructor
  · rintro ⟨φ, hφ⟩
    exact ⟨φ, funext hφ⟩
  · rintro ⟨φ, rfl⟩
    exact ⟨φ, fun _ => rfl⟩

theorem cosmicOrderTuple_permutationInvariant {n : ℕ} :
    PermutationInvariantMap (@cosmicOrderTuple n) := by
  intro σ w
  unfold cosmicOrderTuple
  rw [totalValue_permutationInvariant σ w, meanValue_permutationInvariant σ w,
    pairwiseQuadraticComplexity_permutationInvariant σ w,
    pairwiseAbsoluteDispersion_permutationInvariant σ w,
    distinctLevels_permutationInvariant σ w]

end CanonicalImpersonalAggregates

section AnonymityIndifference

/-- Swapping `a` and `b` exchanges their realized goods while leaving every other bearer
unchanged. -/
theorem swap_world_coords {n : ℕ} (w : Fin n → ℚ) (a b : Fin n) :
    (w ∘ Equiv.swap a b) a = w b ∧
    (w ∘ Equiv.swap a b) b = w a ∧
    ∀ c : Fin n, c ≠ a → c ≠ b → (w ∘ Equiv.swap a b) c = w c := by
  refine ⟨?_, ?_, fun c hca hcb => ?_⟩
  · simp only [Function.comp_apply, Equiv.swap_apply_left]
  · simp only [Function.comp_apply, Equiv.swap_apply_right]
  · simp only [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hca hcb]

/-- Anonymity Indifference Theorem: for any permutation-invariant aggregate functional `F`,
swapping an injured bearer `a`'s allocation with an uninjured bystander `b`'s allocation
produces the exact same global value. -/
theorem anonymous_aggregate_blind_to_victim_swap
    {n : ℕ} {F : (Fin n → ℚ) → ℚ} (hF : PermutationInvariant F)
    (w : Fin n → ℚ) (a b : Fin n) :
    F (w ∘ Equiv.swap a b) = F w := by
  obtain ⟨φ, hφ⟩ := (permutationInvariantMap_iff_exists_multiset_factor F).mp hF
  exact (ModalAndOntology.factors_through_fun_iff outcomeMultiset F).mp
    ⟨φ, fun z => (hφ z).symm⟩ _ _ (outcomeMultiset_comp_perm (Equiv.swap a b) w)

/-- Delivering an increment `δ` directly to `recipient` on top of a baseline profile `base`. -/
def grantTo {n : ℕ} (base : Fin n → ℚ) (recipient : Fin n) (δ : ℚ) : Fin n → ℚ :=
  fun i => base i + if i = recipient then δ else 0

/-- Single-unit transfer on top of a uniform baseline level `baseline`. -/
def unitTransfer {n : ℕ} (baseline : ℚ) (recipient : Fin n) : Fin n → ℚ :=
  grantTo (fun _ => baseline) recipient 1

/-- When two bearers start at equal base levels, redirecting a grant from `a` to `b` is
exactly the transposition `Equiv.swap a b` applied to the outcome vector. -/
theorem grantTo_comp_swap {n : ℕ} {base : Fin n → ℚ} {a b : Fin n}
    (hbase : base a = base b) (δ : ℚ) :
    grantTo base a δ ∘ Equiv.swap a b = grantTo base b δ := by
  funext i
  have hcond : (Equiv.swap a b i = a) ↔ (i = b) := by
    rw [Equiv.swap_apply_eq_iff, Equiv.swap_apply_left]
  simp only [Function.comp_apply, grantTo, Equiv.apply_swap_eq_self hbase i, hcond]

theorem unitTransfer_comp_swap {n : ℕ} (baseline : ℚ) (a b : Fin n) :
    unitTransfer baseline a ∘ Equiv.swap a b = unitTransfer baseline b :=
  grantTo_comp_swap (base := fun _ => baseline) (a := a) (b := b) rfl 1

/-- Any permutation-invariant aggregate functional assigns the exact same score when an
increment `δ` is redirected from injured bearer `a` to an equal-baseline bystander `b`. -/
theorem anonymous_aggregate_blind_to_transfer_redirection
    {n : ℕ} {F : (Fin n → ℚ) → ℚ} (hF : PermutationInvariant F)
    {base : Fin n → ℚ} {a b : Fin n} (hbase : base a = base b) (δ : ℚ) :
    F (grantTo base b δ) = F (grantTo base a δ) := by
  rw [← grantTo_comp_swap hbase δ]
  exact anonymous_aggregate_blind_to_victim_swap hF (grantTo base a δ) a b

end AnonymityIndifference

section AnonymousCertificationImpossibility

/-- General impossibility: no permutation-invariant observable `I : (Fin n → ℚ) → α` into
any codomain `α` and no predicate `P : α → Prop` can separate worlds where bearer `a`
meets `threshold` whenever a distinct bearer `b ≠ a` exists. -/
theorem no_anonymous_invariant_separates_redress
    {n : ℕ} {α : Type*} (a b : Fin n) (hab : a ≠ b) (threshold : ℚ) :
    ¬ ∃ (I : (Fin n → ℚ) → α) (P : α → Prop),
      PermutationInvariantMap I ∧ ∀ w : Fin n → ℚ, P (I w) ↔ w a ≥ threshold := by
  rintro ⟨I, P, hInv, hSep⟩
  let w : Fin n → ℚ := fun i => if i = a then threshold else threshold - 1
  refine ModalAndOntology.no_classifier_of_fiber_separation
    (obs := I) (P := fun v => threshold ≤ v a) (x := w) (y := w ∘ Equiv.swap a b)
    (hInv (Equiv.swap a b) w).symm ?_ ?_ ⟨P, hSep⟩
  · simp [w]
  · simp only [Function.comp_apply, Equiv.swap_apply_left, w, if_neg hab.symm, not_le]
    linarith

/-- No Anonymous Functional Can Certify Non-Fungible Redress:
for `n ≥ 2` and distinct bearers `a ≠ b`, there exists no permutation-invariant functional
`F : (Fin n → ℚ) → ℚ` and no predicate `P : ℚ → Prop` such that
`∀ w, P (F w) ↔ w a ≥ threshold`. -/
theorem no_anonymous_functional_separates_redress
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (threshold : ℚ) :
    ¬ ∃ (F : (Fin n → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧ ∀ w : Fin n → ℚ, P (F w) ↔ w a ≥ threshold := by
  have _ := hn
  exact no_anonymous_invariant_separates_redress a b hab threshold

/-- General fixed-budget impossibility: even when worlds are restricted to nonnegative
allocations on a constant total-budget hyperplane `totalValue w = budget` (with
`0 < threshold ≤ budget`), no permutation-invariant observable `I : (Fin n → ℚ) → α` into
any codomain `α` and no predicate `P : α → Prop` can separate `w a ≥ threshold`. -/
theorem no_anonymous_invariant_separates_redress_on_fixed_budget
    {n : ℕ} {α : Type*} (a b : Fin n) (hab : a ≠ b) {threshold budget : ℚ}
    (hthresh_pos : 0 < threshold) (hle : threshold ≤ budget) :
    ¬ ∃ (I : (Fin n → ℚ) → α) (P : α → Prop),
      PermutationInvariantMap I ∧
      ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → totalValue w = budget →
        (P (I w) ↔ w a ≥ threshold) := by
  rintro ⟨I, P, hInv, hSep⟩
  let grant (r : Fin n) := grantTo (fun _ => 0) r budget
  have hnonneg (r i : Fin n) : 0 ≤ grant r i := by
    by_cases hi : i = r
    · simpa [grant, grantTo, hi] using hthresh_pos.le.trans hle
    · simp [grant, grantTo, hi]
  have htotal (r : Fin n) : totalValue (grant r) = budget := by
    simpa only [grant, grantTo, totalValue, zero_add] using
      (Finset.sum_ite_eq_of_mem' Finset.univ r (fun _ => budget) (Finset.mem_univ r))
  have hswap : grant a ∘ Equiv.swap a b = grant b :=
    grantTo_comp_swap (base := fun _ => 0) (a := a) (b := b) rfl budget
  have hobs := (hInv (Equiv.swap a b) (grant a)).symm.trans (congrArg I hswap)
  have hfiber := (ModalAndOntology.factors_through_pred_iff (fun r => I (grant r))
    (fun r => threshold ≤ grant r a)).mp ⟨P, fun r => hSep _ (hnonneg r) (htotal r)⟩
  have ha : threshold ≤ grant a a := by simpa [grant, grantTo] using hle
  have hb := (hfiber a b hobs).mp ha
  exact (not_le_of_gt hthresh_pos) (by simpa [grant, grantTo, hab] using hb)

/-- Even when worlds are restricted to nonnegative allocations on a fixed total-budget
hyperplane `totalValue w = budget` (with `0 < threshold ≤ budget`), no permutation-invariant
scalar functional `F` and predicate `P` can separate `w a ≥ threshold`. -/
theorem no_anonymous_functional_separates_redress_on_fixed_budget
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) {threshold budget : ℚ}
    (hthresh_pos : 0 < threshold) (hle : threshold ≤ budget) :
    ¬ ∃ (F : (Fin n → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧
      ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → totalValue w = budget →
        (P (F w) ↔ w a ≥ threshold) := by
  have _ := hn
  exact no_anonymous_invariant_separates_redress_on_fixed_budget a b hab hthresh_pos hle

/-- Sharp lower boundary on the nonnegative fixed-budget hyperplane: if `threshold ≤ 0`,
every nonnegative world trivially satisfies `w a ≥ threshold`, so a constant anonymous
functional and constant true predicate separate it. -/
theorem fixed_budget_nonpos_threshold_trivially_separable
    {n : ℕ} (a : Fin n) {threshold budget : ℚ} (hthresh : threshold ≤ 0) :
    ∃ (F : (Fin n → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧
      ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → totalValue w = budget →
        (P (F w) ↔ w a ≥ threshold) := by
  refine ⟨fun _ => 0, fun _ => True, fun _ _ => rfl, fun w hw_nonneg _ => ?_⟩
  exact ⟨fun _ => le_trans hthresh (hw_nonneg a), fun _ => trivial⟩

/-- Sharp upper boundary on the nonnegative fixed-budget hyperplane: if `budget < threshold`,
no nonnegative world with total `budget` can satisfy `w a ≥ threshold`, so a constant
anonymous functional and constant false predicate separate it. -/
theorem fixed_budget_above_budget_threshold_trivially_separable
    {n : ℕ} (a : Fin n) {threshold budget : ℚ} (hgt : budget < threshold) :
    ∃ (F : (Fin n → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧
      ∀ w : Fin n → ℚ, (∀ i, 0 ≤ w i) → totalValue w = budget →
        (P (F w) ↔ w a ≥ threshold) := by
  refine ⟨fun _ => 0, fun _ => False, fun _ _ => rfl, fun w hw_nonneg htot => ?_⟩
  refine ⟨False.elim, fun hge => ?_⟩
  have hle_tot : w a ≤ totalValue w :=
    Finset.single_le_sum (fun i _ => hw_nonneg i) (Finset.mem_univ a)
  linarith

/-- Observing the joint five-component cosmic-order tuple (total value, mean value,
pairwise quadratic complexity, pairwise absolute dispersion, and distinct-level richness)
never separates worlds where bearer `a` satisfies `w a ≥ threshold`. -/
theorem order_and_complexity_tuple_cannot_separate_redress
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (threshold : ℚ) :
    ¬ ∃ P : ℚ × ℚ × ℚ × ℚ × ℚ → Prop,
      ∀ w : Fin n → ℚ, P (cosmicOrderTuple w) ↔ w a ≥ threshold := by
  have _ := hn
  rintro ⟨P, hSep⟩
  exact no_anonymous_invariant_separates_redress a b hab threshold
    ⟨cosmicOrderTuple, P, cosmicOrderTuple_permutationInvariant, hSep⟩

/-- Sharp boundary at `n = 1`: in a single-bearer world, every permutation is the identity,
so the coordinate projection `w ↦ w 0` is permutation-invariant and certifies `w 0 ≥ threshold`.
Hence `n ≥ 2` is the exact minimal population size for the anonymity obstruction. -/
theorem singleton_world_anonymous_separates_redress (threshold : ℚ) :
    ∃ (F : (Fin 1 → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧ ∀ w : Fin 1 → ℚ, P (F w) ↔ w 0 ≥ threshold := by
  refine ⟨fun w => w 0, fun q => q ≥ threshold, ?_, fun _ => Iff.rfl⟩
  intro σ w
  have h0 : σ 0 = 0 := Subsingleton.elim (σ 0) 0
  simp only [Function.comp_apply, h0]

/-- In any population of size `n ≥ 2`, every bearer `a` has a distinct bystander `b ≠ a`. -/
theorem exists_distinct_bearer_of_two_le {n : ℕ} (hn : 2 ≤ n) (a : Fin n) :
    ∃ b : Fin n, a ≠ b := by
  by_cases h0 : a.val = 0
  · refine ⟨⟨1, by omega⟩, fun h => ?_⟩
    have hval : a.val = 1 := congrArg Fin.val h
    omega
  · refine ⟨⟨0, by omega⟩, fun h => ?_⟩
    have hval : a.val = 0 := congrArg Fin.val h
    omega

/-- Exact necessary-and-sufficient population threshold: for every nonempty population (`0 < n`)
and every `threshold : ℚ`, anonymous scalar certification of `w a ≥ threshold` is impossible
for every bearer `a` if and only if `2 ≤ n`. (The side condition `0 < n` excludes the vacuous
empty population `n = 0`.) -/
theorem anonymity_impossibility_iff_two_le {n : ℕ} (hn_pos : 0 < n) (threshold : ℚ) :
    (∀ a : Fin n, ¬ ∃ (F : (Fin n → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧ ∀ w : Fin n → ℚ, P (F w) ↔ w a ≥ threshold) ↔ 2 ≤ n := by
  constructor
  · intro hAll
    by_contra hlt
    have hn1 : n = 1 := by omega
    subst hn1
    exact hAll 0 (singleton_world_anonymous_separates_redress threshold)
  · intro hn a
    obtain ⟨b, hab⟩ := exists_distinct_bearer_of_two_le hn a
    exact no_anonymous_functional_separates_redress hn a b hab threshold

end AnonymousCertificationImpossibility

section ComplexityUpliftWhileVictimWorsens

/-- Parameterized family of worlds indexed by `t : ℚ`: starting from uniform level `floor`,
the designated injured bearer `a` loses `t`, bystander `b` gains `2 * t`, and every other
bearer remains at `floor`. -/
def degradedVictimWorld {n : ℕ} (a b : Fin n) (floor t : ℚ) : Fin n → ℚ :=
  fun i => floor + (if i = a then -t else 0) + (if i = b then 2 * t else 0)

theorem degradedVictimWorld_victim {n : ℕ} {a b : Fin n} (hab : a ≠ b) (floor t : ℚ) :
    degradedVictimWorld a b floor t a = floor - t := by
  unfold degradedVictimWorld
  rw [ite_eq_left rfl, ite_eq_right hab, add_zero]
  ring

theorem degradedVictimWorld_bystander {n : ℕ} {a b : Fin n} (hab : a ≠ b) (floor t : ℚ) :
    degradedVictimWorld a b floor t b = floor + 2 * t := by
  unfold degradedVictimWorld
  rw [ite_eq_right hab.symm, add_zero, ite_eq_left rfl]

theorem degradedVictimWorld_other {n : ℕ} {a b c : Fin n} (hca : c ≠ a) (hcb : c ≠ b)
    (floor t : ℚ) :
    degradedVictimWorld a b floor t c = floor := by
  unfold degradedVictimWorld
  simp only [ite_eq_right hca, ite_eq_right hcb, add_zero]

theorem degradedVictimWorld_zero {n : ℕ} (a b : Fin n) (floor : ℚ) (i : Fin n) :
    degradedVictimWorld a b floor 0 i = floor := by
  unfold degradedVictimWorld
  by_cases hia : i = a
  · by_cases hib : i = b
    · simp only [ite_eq_left hia, ite_eq_left hib]
      ring
    · simp only [ite_eq_left hia, ite_eq_right hib]
      ring
  · by_cases hib : i = b
    · simp only [ite_eq_right hia, ite_eq_left hib]
      ring
    · simp only [ite_eq_right hia, ite_eq_right hib]
      ring

theorem degradedVictimWorld_totalValue {n : ℕ} (a b : Fin n) (floor t : ℚ) :
    totalValue (degradedVictimWorld a b floor t) = (n : ℚ) * floor + t := by
  unfold totalValue degradedVictimWorld
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul,
    Finset.sum_ite_eq_of_mem' Finset.univ a (fun _ => -t) (Finset.mem_univ a),
    Finset.sum_ite_eq_of_mem' Finset.univ b (fun _ => 2 * t) (Finset.mem_univ b)]
  ring

/-- Exact variance-dispersion identity: pairwise squared differences equal
`2 * n * ∑ i, (w i)^2 - 2 * (∑ i, w i)^2`. -/
theorem pairwiseQuadraticComplexity_eq {n : ℕ} (w : Fin n → ℚ) :
    pairwiseQuadraticComplexity w =
      2 * (n : ℚ) * powerSum 2 w - 2 * (totalValue w) ^ 2 := by
  unfold pairwiseQuadraticComplexity powerSum totalValue
  calc
    ∑ i : Fin n, ∑ j : Fin n, (w i - w j) ^ 2
        = ∑ i : Fin n, ∑ j : Fin n, ((w i) ^ 2 + (w j) ^ 2 - 2 * (w i * w j)) := by
            refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
            ring
    _ = ∑ i : Fin n, ((∑ _j : Fin n, (w i) ^ 2) + (∑ j : Fin n, (w j) ^ 2) -
          ∑ j : Fin n, 2 * (w i * w j)) := by
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
    _ = (∑ i : Fin n, (n : ℚ) * (w i) ^ 2) + (∑ _i : Fin n, ∑ j : Fin n, (w j) ^ 2) -
          ∑ i : Fin n, ∑ j : Fin n, 2 * (w i * w j) := by
            rw [Finset.sum_sub_distrib, Finset.sum_add_distrib]
            congr 1
            congr 1
            refine Finset.sum_congr rfl fun i _ => ?_
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    _ = (n : ℚ) * (∑ i : Fin n, (w i) ^ 2) + (n : ℚ) * (∑ j : Fin n, (w j) ^ 2) -
          2 * ((∑ i : Fin n, w i) * (∑ j : Fin n, w j)) := by
            rw [← Finset.mul_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
              nsmul_eq_mul]
            congr 1
            calc
              ∑ i : Fin n, ∑ j : Fin n, 2 * (w i * w j)
                  = ∑ i : Fin n, (2 * w i) * ∑ j : Fin n, w j := by
                      refine Finset.sum_congr rfl fun i _ => ?_
                      rw [Finset.mul_sum]
                      refine Finset.sum_congr rfl fun j _ => by ring
              _ = (∑ i : Fin n, 2 * w i) * ∑ j : Fin n, w j := (Finset.sum_mul ..).symm
              _ = 2 * ((∑ i : Fin n, w i) * ∑ j : Fin n, w j) := by
                      rw [← Finset.mul_sum]
                      ring
    _ = 2 * (n : ℚ) * (∑ i : Fin n, (w i) ^ 2) - 2 * (∑ i : Fin n, w i) ^ 2 := by ring

theorem pairwiseQuadraticComplexity_add_const {n : ℕ} (w : Fin n → ℚ) (c : ℚ) :
    pairwiseQuadraticComplexity (fun i => w i + c) = pairwiseQuadraticComplexity w := by
  unfold pairwiseQuadraticComplexity
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem degradedVictimWorld_quadraticComplexity {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (floor t : ℚ) :
    pairwiseQuadraticComplexity (degradedVictimWorld a b floor t) =
      (10 * (n : ℚ) - 2) * t ^ 2 := by
  let d : Fin n → ℚ := fun i => (if i = a then -t else 0) + (if i = b then 2 * t else 0)
  have hshift : degradedVictimWorld a b floor t = fun i => d i + floor := by
    funext i
    unfold degradedVictimWorld
    dsimp only [d]
    ring
  rw [hshift, pairwiseQuadraticComplexity_add_const, pairwiseQuadraticComplexity_eq]
  have htot : totalValue d = t := by
    unfold totalValue
    dsimp only [d]
    rw [Finset.sum_add_distrib,
      Finset.sum_ite_eq_of_mem' Finset.univ a (fun _ => -t) (Finset.mem_univ a),
      Finset.sum_ite_eq_of_mem' Finset.univ b (fun _ => 2 * t) (Finset.mem_univ b)]
    ring
  have hsq : powerSum 2 d = 5 * t ^ 2 := by
    unfold powerSum
    have hsum : ∑ i : Fin n, (d i) ^ 2 = (d a) ^ 2 + (d b) ^ 2 := by
      refine Fintype.sum_eq_add a b hab fun x ⟨hxa, hxb⟩ => ?_
      have hdx : d x = 0 := by simp only [d, ite_eq_right hxa, ite_eq_right hxb, add_zero]
      rw [hdx]
      ring
    rw [hsum]
    have hda : d a = -t := by
      dsimp only [d]
      rw [ite_eq_left rfl, ite_eq_right hab, add_zero]
    have hdb : d b = 2 * t := by
      dsimp only [d]
      rw [ite_eq_right hab.symm, ite_eq_left rfl, zero_add]
    rw [hda, hdb]
    ring
  rw [htot, hsq]
  ring

theorem pairwiseAbsoluteDispersion_add_const {n : ℕ} (w : Fin n → ℚ) (c : ℚ) :
    pairwiseAbsoluteDispersion (fun i => w i + c) = pairwiseAbsoluteDispersion w := by
  unfold pairwiseAbsoluteDispersion
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  congr 1
  ring

theorem degradedVictimWorld_absoluteDispersion {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (floor t : ℚ) :
    pairwiseAbsoluteDispersion (degradedVictimWorld a b floor t) =
      (6 * (n : ℚ) - 6) * |t| := by
  let d : Fin n → ℚ := fun i => (if i = a then -t else 0) + (if i = b then 2 * t else 0)
  have hshift : degradedVictimWorld a b floor t = fun i => d i + floor := by
    funext i
    unfold degradedVictimWorld
    dsimp only [d]
    ring
  rw [hshift, pairwiseAbsoluteDispersion_add_const]
  have hda : d a = -t := by
    dsimp only [d]
    rw [ite_eq_left rfl, ite_eq_right hab, add_zero]
  have hdb : d b = 2 * t := by
    dsimp only [d]
    rw [ite_eq_right hab.symm, ite_eq_left rfl, zero_add]
  have hd_other : ∀ x : Fin n, x ≠ a ∧ x ≠ b → d x = 0 := by
    intro x ⟨hxa, hxb⟩
    simp only [d, ite_eq_right hxa, ite_eq_right hxb, add_zero]
  have habs2 : |2 * t| = 2 * |t| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 2)]
  have habs3 : |3 * t| = 3 * |t| := by
    rw [abs_mul, abs_of_nonneg (by norm_num : (0 : ℚ) ≤ 3)]
  have hrow_a : ∑ j : Fin n, |d a - d j| = ((n : ℚ) + 1) * |t| := by
    have hsplit : ∑ j : Fin n, |d a - d j| =
        ∑ j : Fin n, (|t| + (|d a - d j| - |t|)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrem : ∑ j : Fin n, (|d a - d j| - |t|) =
        (|d a - d a| - |t|) + (|d a - d b| - |t|) := by
      refine Fintype.sum_eq_add a b hab fun x hx => ?_
      rw [hda, hd_other x hx, sub_zero, abs_neg, sub_self]
    rw [hrem, sub_self, abs_zero, hda, hdb]
    have h3 : |-t - 2 * t| = 3 * |t| := by
      have hring : -t - 2 * t = -(3 * t) := by ring
      rw [hring, abs_neg, habs3]
    rw [h3]
    ring
  have hrow_b : ∑ j : Fin n, |d b - d j| = (2 * (n : ℚ) - 1) * |t| := by
    have hsplit : ∑ j : Fin n, |d b - d j| =
        ∑ j : Fin n, (2 * |t| + (|d b - d j| - 2 * |t|)) :=
      Finset.sum_congr rfl fun j _ => by ring
    rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrem : ∑ j : Fin n, (|d b - d j| - 2 * |t|) =
        (|d b - d a| - 2 * |t|) + (|d b - d b| - 2 * |t|) := by
      refine Fintype.sum_eq_add a b hab fun x hx => ?_
      rw [hdb, hd_other x hx, sub_zero, habs2, sub_self]
    rw [hrem, sub_self, abs_zero, hdb, hda]
    have h3 : |2 * t - -t| = 3 * |t| := by
      have hring : 2 * t - -t = 3 * t := by ring
      rw [hring, habs3]
    rw [h3]
    ring
  have hrow_other : ∀ x : Fin n, x ≠ a ∧ x ≠ b → ∑ j : Fin n, |d x - d j| = 3 * |t| := by
    intro x hx
    rw [hd_other x hx]
    have hsum : ∑ j : Fin n, |(0 : ℚ) - d j| = |(0 : ℚ) - d a| + |(0 : ℚ) - d b| := by
      refine Fintype.sum_eq_add a b hab fun y hy => ?_
      rw [hd_other y hy, sub_self, abs_zero]
    rw [hsum, hda, hdb]
    have h1 : |(0 : ℚ) - -t| = |t| := by
      have hring : (0 : ℚ) - -t = t := by ring
      rw [hring]
    have h2 : |(0 : ℚ) - 2 * t| = 2 * |t| := by
      have hring : (0 : ℚ) - 2 * t = -(2 * t) := by ring
      rw [hring, abs_neg, habs2]
    rw [h1, h2]
    ring
  unfold pairwiseAbsoluteDispersion
  have houter : ∑ i : Fin n, ∑ j : Fin n, |d i - d j| =
      ∑ i : Fin n, (3 * |t| + ((∑ j : Fin n, |d i - d j|) - 3 * |t|)) :=
    Finset.sum_congr rfl fun i _ => by ring
  rw [houter, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul]
  have hrem_outer : ∑ i : Fin n, ((∑ j : Fin n, |d i - d j|) - 3 * |t|) =
      ((∑ j : Fin n, |d a - d j|) - 3 * |t|) + ((∑ j : Fin n, |d b - d j|) - 3 * |t|) := by
    refine Fintype.sum_eq_add a b hab fun x hx => ?_
    rw [hrow_other x hx, sub_self]
  rw [hrem_outer, hrow_a, hrow_b]
  ring

theorem degradedVictimWorld_distinctLevels_zero {n : ℕ} (a b : Fin n) (floor : ℚ) :
    distinctLevels (degradedVictimWorld a b floor 0) = 1 := by
  unfold distinctLevels
  have himg : Finset.univ.image (degradedVictimWorld a b floor 0) = {floor} := by
    ext q
    simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
    constructor
    · rintro ⟨i, rfl⟩
      exact degradedVictimWorld_zero a b floor i
    · intro hq
      rw [hq]
      exact ⟨a, degradedVictimWorld_zero a b floor a⟩
  rw [himg, Finset.card_singleton]
  norm_num

theorem degradedVictimWorld_distinctLevels_gt_one {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    (floor : ℚ) {t : ℚ} (ht : t ≠ 0) :
    (1 : ℚ) < distinctLevels (degradedVictimWorld a b floor t) := by
  unfold distinctLevels
  have hne : degradedVictimWorld a b floor t a ≠ degradedVictimWorld a b floor t b := by
    rw [degradedVictimWorld_victim hab, degradedVictimWorld_bystander hab]
    intro h
    apply ht
    linarith
  have hcard : 1 < (Finset.univ.image (degradedVictimWorld a b floor t)).card :=
    Finset.one_lt_card.mpr
      ⟨degradedVictimWorld a b floor t a,
        Finset.mem_image_of_mem _ (Finset.mem_univ a),
        degradedVictimWorld a b floor t b,
        Finset.mem_image_of_mem _ (Finset.mem_univ b),
        hne⟩
  exact_mod_cast hcard

theorem degradedVictimWorld_nashProduct_zero {n : ℕ} (a b : Fin n) (floor : ℚ) :
    nashProduct (degradedVictimWorld a b floor 0) = floor ^ n := by
  unfold nashProduct
  calc
    ∏ i : Fin n, degradedVictimWorld a b floor 0 i
        = ∏ _i : Fin n, floor :=
            Finset.prod_congr rfl fun i _ => degradedVictimWorld_zero a b floor i
    _ = floor ^ n := by
          rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]

theorem degradedVictimWorld_nashProduct_gt {n : ℕ} {a b : Fin n} (hab : a ≠ b)
    {floor t : ℚ} (hfloor : 0 < floor) (ht : 0 < t) (hsmall : 2 * t < floor) :
    nashProduct (degradedVictimWorld a b floor 0) <
      nashProduct (degradedVictimWorld a b floor t) := by
  rw [degradedVictimWorld_nashProduct_zero]
  unfold nashProduct
  have hfloor_ne : floor ≠ 0 := ne_of_gt hfloor
  have hprod : ∏ i : Fin n, degradedVictimWorld a b floor t i =
      floor ^ n * ((floor - t) / floor * ((floor + 2 * t) / floor)) := by
    calc
      ∏ i : Fin n, degradedVictimWorld a b floor t i
          = ∏ i : Fin n, (floor * (degradedVictimWorld a b floor t i / floor)) :=
              Finset.prod_congr rfl fun i _ => (mul_div_cancel₀ _ hfloor_ne).symm
      _ = (∏ _i : Fin n, floor) * ∏ i : Fin n, (degradedVictimWorld a b floor t i / floor) :=
            Finset.prod_mul_distrib
      _ = floor ^ n *
            ((degradedVictimWorld a b floor t a / floor) *
              (degradedVictimWorld a b floor t b / floor)) := by
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
            congr 1
            refine Fintype.prod_eq_mul a b hab fun x ⟨hxa, hxb⟩ => ?_
            rw [degradedVictimWorld_other hxa hxb, div_self hfloor_ne]
      _ = floor ^ n * ((floor - t) / floor * ((floor + 2 * t) / floor)) := by
            rw [degradedVictimWorld_victim hab, degradedVictimWorld_bystander hab]
  rw [hprod]
  have hfactor : (1 : ℚ) < (floor - t) / floor * ((floor + 2 * t) / floor) := by
    have hnum : floor * floor < (floor - t) * (floor + 2 * t) := by
      have hpos : (0 : ℚ) < t * (floor - 2 * t) := mul_pos ht (by linarith)
      have hring : (floor - t) * (floor + 2 * t) - floor * floor = t * (floor - 2 * t) := by ring
      linarith
    have hff_pos : (0 : ℚ) < floor * floor := mul_pos hfloor hfloor
    have hdiv : (1 : ℚ) < ((floor - t) * (floor + 2 * t)) / (floor * floor) := by
      rw [← div_self (ne_of_gt hff_pos)]
      exact div_lt_div_of_pos_right hnum hff_pos
    rw [div_mul_div_comm]
    exact hdiv
  have hpow : (0 : ℚ) < floor ^ n := pow_pos hfloor n
  simpa only [mul_one] using mul_lt_mul_of_pos_left hfactor hpow

/-- Complexity / Aggregate Uplift Does Not Protect the Victim:
For any `n ≥ 2`, any distinct bearers `a ≠ b`, any survival/redress floor `floor`, and any
progression `0 ≤ t₁ < t₂`, the parameterized family `degradedVictimWorld a b floor` strictly
increases total value, mean value, symmetry-invariant pairwise quadratic complexity, and
symmetry-invariant pairwise absolute dispersion, while strictly decreasing bearer `a`'s
welfare below `floor`. -/
theorem complexity_strictly_improves_while_victim_worsens
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (floor : ℚ)
    {t₁ t₂ : ℚ} (ht₁ : 0 ≤ t₁) (hlt : t₁ < t₂) :
    let w₁ := degradedVictimWorld a b floor t₁
    let w₂ := degradedVictimWorld a b floor t₂
    totalValue w₁ < totalValue w₂ ∧
    meanValue w₁ < meanValue w₂ ∧
    pairwiseQuadraticComplexity w₁ < pairwiseQuadraticComplexity w₂ ∧
    pairwiseAbsoluteDispersion w₁ < pairwiseAbsoluteDispersion w₂ ∧
    w₂ a < w₁ a ∧
    w₂ a < floor := by
  dsimp only
  have hn_rat : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn_pos : (0 : ℚ) < (n : ℚ) := by linarith
  have ht₂_nonneg : 0 ≤ t₂ := by linarith
  have htot : totalValue (degradedVictimWorld a b floor t₁) <
      totalValue (degradedVictimWorld a b floor t₂) := by
    rw [degradedVictimWorld_totalValue, degradedVictimWorld_totalValue]
    linarith
  have hmean : meanValue (degradedVictimWorld a b floor t₁) <
      meanValue (degradedVictimWorld a b floor t₂) := by
    unfold meanValue
    exact div_lt_div_of_pos_right htot hn_pos
  have hquad : pairwiseQuadraticComplexity (degradedVictimWorld a b floor t₁) <
      pairwiseQuadraticComplexity (degradedVictimWorld a b floor t₂) := by
    rw [degradedVictimWorld_quadraticComplexity hab, degradedVictimWorld_quadraticComplexity hab]
    have hcoeff : (0 : ℚ) < 10 * (n : ℚ) - 2 := by linarith
    have hsq : t₁ ^ 2 < t₂ ^ 2 := by
      have hring : t₂ ^ 2 - t₁ ^ 2 = (t₂ - t₁) * (t₂ + t₁) := by ring
      have hpos : (0 : ℚ) < (t₂ - t₁) * (t₂ + t₁) := mul_pos (by linarith) (by linarith)
      linarith
    exact mul_lt_mul_of_pos_left hsq hcoeff
  have habs : pairwiseAbsoluteDispersion (degradedVictimWorld a b floor t₁) <
      pairwiseAbsoluteDispersion (degradedVictimWorld a b floor t₂) := by
    rw [degradedVictimWorld_absoluteDispersion hab, degradedVictimWorld_absoluteDispersion hab,
      abs_of_nonneg ht₁, abs_of_nonneg ht₂_nonneg]
    have hcoeff : (0 : ℚ) < 6 * (n : ℚ) - 6 := by linarith
    exact mul_lt_mul_of_pos_left hlt hcoeff
  have hvic : degradedVictimWorld a b floor t₂ a < degradedVictimWorld a b floor t₁ a := by
    rw [degradedVictimWorld_victim hab, degradedVictimWorld_victim hab]
    linarith
  have hbelow : degradedVictimWorld a b floor t₂ a < floor := by
    rw [degradedVictimWorld_victim hab]
    linarith
  exact ⟨htot, hmean, hquad, habs, hvic, hbelow⟩

/-- In the positive interior regime `0 < t < floor / 2`, every bearer remains strictly positive
and total value, mean value, quadratic complexity, absolute dispersion, distinct-level
richness, and the multiplicative Nash product ALL strictly increase relative to the uniform
floor world, while the designated injured bearer `a` drops strictly below `floor`. -/
theorem nash_and_diversity_improve_while_victim_worsens
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b)
    {floor t : ℚ} (hfloor : 0 < floor) (ht : 0 < t) (hsmall : 2 * t < floor) :
    let w₀ := degradedVictimWorld a b floor 0
    let w := degradedVictimWorld a b floor t
    (∀ i : Fin n, 0 < w i) ∧
    totalValue w₀ < totalValue w ∧
    meanValue w₀ < meanValue w ∧
    pairwiseQuadraticComplexity w₀ < pairwiseQuadraticComplexity w ∧
    pairwiseAbsoluteDispersion w₀ < pairwiseAbsoluteDispersion w ∧
    distinctLevels w₀ < distinctLevels w ∧
    nashProduct w₀ < nashProduct w ∧
    w a < floor ∧
    w₀ a = floor := by
  dsimp only
  obtain ⟨htot, hmean, hquad, habs, _, hbelow⟩ :=
    complexity_strictly_improves_while_victim_worsens hn a b hab floor le_rfl ht
  have hpos : ∀ i : Fin n, 0 < degradedVictimWorld a b floor t i := by
    intro i
    by_cases hia : i = a
    · subst hia
      rw [degradedVictimWorld_victim hab]
      linarith
    · by_cases hib : i = b
      · subst hib
        rw [degradedVictimWorld_bystander hab]
        linarith
      · rw [degradedVictimWorld_other hia hib]
        exact hfloor
  have hdiv : distinctLevels (degradedVictimWorld a b floor 0) <
      distinctLevels (degradedVictimWorld a b floor t) := by
    rw [degradedVictimWorld_distinctLevels_zero a b floor]
    exact degradedVictimWorld_distinctLevels_gt_one hab floor (ne_of_gt ht)
  have hnash : nashProduct (degradedVictimWorld a b floor 0) <
      nashProduct (degradedVictimWorld a b floor t) :=
    degradedVictimWorld_nashProduct_gt hab hfloor ht hsmall
  have hw0 : degradedVictimWorld a b floor 0 a = floor := by
    rw [degradedVictimWorld_victim hab]
    ring
  exact ⟨hpos, htot, hmean, hquad, habs, hdiv, hnash, hbelow, hw0⟩

/-- Unbounded divergence between global aggregate/complexity scores and victim welfare:
for any `n ≥ 2`, distinct `a ≠ b`, and arbitrary target thresholds `M`, `C`, and harm
ceiling `H`, there exists a world `w` with `totalValue w ≥ M` and
`pairwiseQuadraticComplexity w ≥ C` while `w a ≤ H`. -/
theorem arbitrary_aggregate_and_complexity_with_arbitrary_victim_harm
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (M C H : ℚ) :
    ∃ w : Fin n → ℚ,
      M ≤ totalValue w ∧ C ≤ pairwiseQuadraticComplexity w ∧ w a ≤ H := by
  let t : ℚ := max 1 (max M (max C (-H)))
  have ht1 : (1 : ℚ) ≤ t := le_max_left _ _
  have htM : M ≤ t := le_trans (le_max_left _ _) (le_max_right _ _)
  have htC : C ≤ t :=
    le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) (le_max_right _ _)
  have htH : -H ≤ t :=
    le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) (le_max_right _ _)
  refine ⟨degradedVictimWorld a b 0 t, ?_, ?_, ?_⟩
  · rw [degradedVictimWorld_totalValue, mul_zero, zero_add]
    exact htM
  · rw [degradedVictimWorld_quadraticComplexity hab]
    have hn_rat : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
    have hterm1 : (0 : ℚ) ≤ (10 * (n : ℚ) - 3) * t ^ 2 :=
      mul_nonneg (by linarith) (sq_nonneg t)
    have hterm2 : (0 : ℚ) ≤ t * (t - 1) :=
      mul_nonneg (by linarith) (by linarith)
    have hdecomp : (10 * (n : ℚ) - 2) * t ^ 2 - t =
        (10 * (n : ℚ) - 3) * t ^ 2 + t * (t - 1) := by ring
    linarith
  · rw [degradedVictimWorld_victim hab]
    linarith

/-- Egalitarian / Inequality-Averse Aggregates Also Fail to Protect a Designated Victim:
For any `n ≥ 2`, distinct bearers `a ≠ b`, and any survival/redress floor `floor : ℚ`,
there exist worlds `w₁, w₂` such that Rawlsian maximin (`rawlsianMin`), total value,
mean value, and Gini-adjusted welfare (`giniAdjustedWelfare α` for every inequality
penalty `α ≥ 0`) ALL strictly improve from `w₁` to `w₂` while pairwise absolute dispersion
strictly decreases, yet the designated bearer `a` drops strictly below `floor` (from
`w₁ a = floor` to `w₂ a = floor - 1`). -/
theorem egalitarian_aggregates_improve_while_victim_worsens
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (floor : ℚ) :
    ∃ w₁ w₂ : Fin n → ℚ,
      let hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
      w₁ a = floor ∧
      w₂ a < floor ∧
      w₂ a < w₁ a ∧
      rawlsianMin hn_pos w₁ < rawlsianMin hn_pos w₂ ∧
      totalValue w₁ < totalValue w₂ ∧
      meanValue w₁ < meanValue w₂ ∧
      pairwiseAbsoluteDispersion w₂ < pairwiseAbsoluteDispersion w₁ ∧
      (∀ α : ℚ, 0 ≤ α → giniAdjustedWelfare α w₁ < giniAdjustedWelfare α w₂) := by
  let hn_pos : 0 < n := Nat.lt_of_lt_of_le Nat.zero_lt_two hn
  let d₁ : Fin n → ℚ := fun i => if i = b then -4 else 0
  let d₂ : Fin n → ℚ := fun i => (if i = a then -1 else 0) + (if i = b then -2 else 0)
  let w₁ : Fin n → ℚ := fun i => d₁ i + floor
  let w₂ : Fin n → ℚ := fun i => d₂ i + floor
  have hd₁_a : d₁ a = 0 := by simp only [d₁, ite_eq_right hab]
  have hd₁_b : d₁ b = -4 := by
    dsimp only [d₁]
    rw [ite_eq_left rfl]
  have hd₁_other : ∀ x : Fin n, x ≠ b → d₁ x = 0 := fun x hxb => by
    simp only [d₁, ite_eq_right hxb]
  have hd₂_a : d₂ a = -1 := by
    dsimp only [d₂]
    rw [ite_eq_left rfl, ite_eq_right hab, add_zero]
  have hd₂_b : d₂ b = -2 := by
    dsimp only [d₂]
    rw [ite_eq_right hab.symm, ite_eq_left rfl, zero_add]
  have hd₂_other : ∀ x : Fin n, x ≠ a ∧ x ≠ b → d₂ x = 0 := fun x ⟨hxa, hxb⟩ => by
    simp only [d₂, ite_eq_right hxa, ite_eq_right hxb, add_zero]
  have hw₁_a : w₁ a = floor := by
    dsimp only [w₁]
    rw [hd₁_a, zero_add]
  have hw₂_a : w₂ a = floor - 1 := by
    dsimp only [w₂]
    rw [hd₂_a]
    ring
  have hw₁_b : w₁ b = floor - 4 := by
    dsimp only [w₁]
    rw [hd₁_b]
    ring
  have hw₂_b : w₂ b = floor - 2 := by
    dsimp only [w₂]
    rw [hd₂_b]
    ring
  have hmin₁ : rawlsianMin hn_pos w₁ = floor - 4 := by
    unfold rawlsianMin
    apply le_antisymm
    · calc
        Finset.univ.inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ w₁ ≤ w₁ b :=
          Finset.inf'_le w₁ (Finset.mem_univ b)
        _ = floor - 4 := hw₁_b
    · refine Finset.le_inf' _ _ fun i _ => ?_
      dsimp only [w₁]
      by_cases hib : i = b
      · subst hib
        rw [hd₁_b]
        linarith
      · rw [hd₁_other i hib]
        linarith
  have hmin₂ : rawlsianMin hn_pos w₂ = floor - 2 := by
    unfold rawlsianMin
    apply le_antisymm
    · calc
        Finset.univ.inf' ⟨⟨0, hn_pos⟩, Finset.mem_univ _⟩ w₂ ≤ w₂ b :=
          Finset.inf'_le w₂ (Finset.mem_univ b)
        _ = floor - 2 := hw₂_b
    · refine Finset.le_inf' _ _ fun i _ => ?_
      dsimp only [w₂]
      by_cases hia : i = a
      · subst hia
        rw [hd₂_a]
        linarith
      · by_cases hib : i = b
        · subst hib
          rw [hd₂_b]
          linarith
        · rw [hd₂_other i ⟨hia, hib⟩]
          linarith
  have htot₁ : totalValue w₁ = (n : ℚ) * floor - 4 := by
    unfold totalValue
    dsimp only [w₁, d₁]
    rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      nsmul_eq_mul,
      Finset.sum_ite_eq_of_mem' Finset.univ b (fun _ => (-4 : ℚ)) (Finset.mem_univ b)]
    ring
  have htot₂ : totalValue w₂ = (n : ℚ) * floor - 3 := by
    unfold totalValue
    dsimp only [w₂, d₂]
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul,
      Finset.sum_ite_eq_of_mem' Finset.univ a (fun _ => (-1 : ℚ)) (Finset.mem_univ a),
      Finset.sum_ite_eq_of_mem' Finset.univ b (fun _ => (-2 : ℚ)) (Finset.mem_univ b)]
    ring
  have hdisp₁ : pairwiseAbsoluteDispersion w₁ = 8 * (n : ℚ) - 8 := by
    dsimp only [w₁]
    rw [pairwiseAbsoluteDispersion_add_const]
    have hrow₁_b : ∑ j : Fin n, |d₁ b - d₁ j| = 4 * (n : ℚ) - 4 := by
      have hsplit : ∑ j : Fin n, |d₁ b - d₁ j| =
          ∑ j : Fin n, ((4 : ℚ) + (|d₁ b - d₁ j| - 4)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hrem : ∑ j : Fin n, (|d₁ b - d₁ j| - 4) = |d₁ b - d₁ b| - 4 := by
        refine Fintype.sum_eq_single b fun x hxb => ?_
        rw [hd₁_b, hd₁_other x hxb]
        norm_num
      rw [hrem, sub_self, abs_zero]
      ring
    have hrow₁_other : ∀ x : Fin n, x ≠ b → ∑ j : Fin n, |d₁ x - d₁ j| = 4 := by
      intro x hxb
      rw [hd₁_other x hxb]
      have hsum : ∑ j : Fin n, |(0 : ℚ) - d₁ j| = |(0 : ℚ) - d₁ b| := by
        refine Fintype.sum_eq_single b fun y hyb => ?_
        rw [hd₁_other y hyb, sub_self, abs_zero]
      rw [hsum, hd₁_b]
      norm_num
    unfold pairwiseAbsoluteDispersion
    have houter : ∑ i : Fin n, ∑ j : Fin n, |d₁ i - d₁ j| =
        ∑ i : Fin n, ((4 : ℚ) + ((∑ j : Fin n, |d₁ i - d₁ j|) - 4)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [houter, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrem_outer : ∑ i : Fin n, ((∑ j : Fin n, |d₁ i - d₁ j|) - 4) =
        (∑ j : Fin n, |d₁ b - d₁ j|) - 4 := by
      refine Fintype.sum_eq_single b fun x hxb => ?_
      rw [hrow₁_other x hxb, sub_self]
    rw [hrem_outer, hrow₁_b]
    ring
  have hdisp₂ : pairwiseAbsoluteDispersion w₂ = 6 * (n : ℚ) - 10 := by
    dsimp only [w₂]
    rw [pairwiseAbsoluteDispersion_add_const]
    have hrow₂_a : ∑ j : Fin n, |d₂ a - d₂ j| = (n : ℚ) - 1 := by
      have hsplit : ∑ j : Fin n, |d₂ a - d₂ j| =
          ∑ j : Fin n, ((1 : ℚ) + (|d₂ a - d₂ j| - 1)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hrem : ∑ j : Fin n, (|d₂ a - d₂ j| - 1) =
          (|d₂ a - d₂ a| - 1) + (|d₂ a - d₂ b| - 1) := by
        refine Fintype.sum_eq_add a b hab fun x hx => ?_
        rw [hd₂_a, hd₂_other x hx]
        norm_num
      rw [hrem, sub_self, abs_zero, hd₂_a, hd₂_b]
      have h1 : |(-1 : ℚ) - -2| = 1 := by norm_num
      rw [h1]
      ring
    have hrow₂_b : ∑ j : Fin n, |d₂ b - d₂ j| = 2 * (n : ℚ) - 3 := by
      have hsplit : ∑ j : Fin n, |d₂ b - d₂ j| =
          ∑ j : Fin n, ((2 : ℚ) + (|d₂ b - d₂ j| - 2)) :=
        Finset.sum_congr rfl fun j _ => by ring
      rw [hsplit, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul]
      have hrem : ∑ j : Fin n, (|d₂ b - d₂ j| - 2) =
          (|d₂ b - d₂ a| - 2) + (|d₂ b - d₂ b| - 2) := by
        refine Fintype.sum_eq_add a b hab fun x hx => ?_
        rw [hd₂_b, hd₂_other x hx]
        norm_num
      rw [hrem, sub_self, abs_zero, hd₂_b, hd₂_a]
      have h1 : |(-2 : ℚ) - -1| = 1 := by norm_num
      rw [h1]
      ring
    have hrow₂_other : ∀ x : Fin n, x ≠ a ∧ x ≠ b → ∑ j : Fin n, |d₂ x - d₂ j| = 3 := by
      intro x hx
      rw [hd₂_other x hx]
      have hsum : ∑ j : Fin n, |(0 : ℚ) - d₂ j| = |(0 : ℚ) - d₂ a| + |(0 : ℚ) - d₂ b| := by
        refine Fintype.sum_eq_add a b hab fun y hy => ?_
        rw [hd₂_other y hy, sub_self, abs_zero]
      rw [hsum, hd₂_a, hd₂_b]
      norm_num
    unfold pairwiseAbsoluteDispersion
    have houter : ∑ i : Fin n, ∑ j : Fin n, |d₂ i - d₂ j| =
        ∑ i : Fin n, ((3 : ℚ) + ((∑ j : Fin n, |d₂ i - d₂ j|) - 3)) :=
      Finset.sum_congr rfl fun i _ => by ring
    rw [houter, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ,
      Fintype.card_fin, nsmul_eq_mul]
    have hrem_outer : ∑ i : Fin n, ((∑ j : Fin n, |d₂ i - d₂ j|) - 3) =
        ((∑ j : Fin n, |d₂ a - d₂ j|) - 3) + ((∑ j : Fin n, |d₂ b - d₂ j|) - 3) := by
      refine Fintype.sum_eq_add a b hab fun x hx => ?_
      rw [hrow₂_other x hx, sub_self]
    rw [hrem_outer, hrow₂_a, hrow₂_b]
    ring
  have hn_rat : (2 : ℚ) ≤ (n : ℚ) := by exact_mod_cast hn
  have hn_qpos : (0 : ℚ) < (n : ℚ) := by linarith
  have htot_lt : totalValue w₁ < totalValue w₂ := by
    rw [htot₁, htot₂]
    linarith
  have hdisp_lt : pairwiseAbsoluteDispersion w₂ < pairwiseAbsoluteDispersion w₁ := by
    rw [hdisp₁, hdisp₂]
    linarith
  refine ⟨w₁, w₂, ?_⟩
  dsimp only
  refine ⟨hw₁_a, by rw [hw₂_a]; linarith, by rw [hw₁_a, hw₂_a]; linarith,
    by rw [hmin₁, hmin₂]; linarith, htot_lt, ?_, hdisp_lt, ?_⟩
  · unfold meanValue
    exact div_lt_div_of_pos_right htot_lt hn_qpos
  · intro α hα
    unfold giniAdjustedWelfare
    have hdiff_disp : 0 ≤ α * (pairwiseAbsoluteDispersion w₁ - pairwiseAbsoluteDispersion w₂) :=
      mul_nonneg hα (by linarith)
    have hring : (totalValue w₂ - α * pairwiseAbsoluteDispersion w₂) -
        (totalValue w₁ - α * pairwiseAbsoluteDispersion w₁) =
        (totalValue w₂ - totalValue w₁) +
          α * (pairwiseAbsoluteDispersion w₁ - pairwiseAbsoluteDispersion w₂) := by ring
    linarith

end ComplexityUpliftWhileVictimWorsens

section RecipientIndexedFidelityAndHallBridge

/-- Explicit bearer-indexed fidelity floor: designated bearer `a` receives at least `r_a`. -/
def RecipientFloor {n : ℕ} (a : Fin n) (r_a : ℚ) (w : Fin n → ℚ) : Prop :=
  r_a ≤ w a

instance instDecidableRecipientFloor {n : ℕ} (a : Fin n) (r_a : ℚ) (w : Fin n → ℚ) :
    Decidable (RecipientFloor a r_a w) :=
  inferInstanceAs (Decidable (r_a ≤ w a))

/-- Vector-indexed fidelity floors: every bearer `i` meets their own floor `r i`. -/
def AllRecipientFloors {n : ℕ} (r : Fin n → ℚ) (w : Fin n → ℚ) : Prop :=
  ∀ i : Fin n, r i ≤ w i

/-- Whenever a world meets bearer `a`'s floor `r_a` while another bearer `b` sits strictly
below `r_a`, the bearer-indexed floor strictly breaks swap symmetry and permutation
invariance on that world. -/
theorem recipientFloor_breaks_swap_symmetry
    {n : ℕ} {a b : Fin n} {r_a : ℚ} {w : Fin n → ℚ}
    (ha : r_a ≤ w a) (hb : w b < r_a) :
    RecipientFloor a r_a w ∧
    ¬ RecipientFloor a r_a (w ∘ Equiv.swap a b) ∧
    ¬ (∀ σ : Equiv.Perm (Fin n),
        RecipientFloor a r_a (w ∘ σ) ↔ RecipientFloor a r_a w) := by
  have hsat : RecipientFloor a r_a w := ha
  have hnsat : ¬ RecipientFloor a r_a (w ∘ Equiv.swap a b) := by
    unfold RecipientFloor
    simp only [Function.comp_apply, Equiv.swap_apply_left]
    exact not_le_of_gt hb
  exact ⟨hsat, hnsat, fun hInv => hnsat ((hInv (Equiv.swap a b)).mpr hsat)⟩

/-- Exact symmetry-breaking boundary for per-bearer floors: a floor vector `r : Fin n → ℚ`
is permutation-invariant if and only if all bearers carry the exact same uniform floor. -/
theorem allRecipientFloors_permutationInvariant_iff_const {n : ℕ} (r : Fin n → ℚ) :
    PermutationInvariantPred (AllRecipientFloors r) ↔ ∀ i j : Fin n, r i = r j := by
  constructor
  · intro hInv i j
    by_contra hne
    rcases lt_or_gt_of_ne hne with hij | hji
    · have hsat : AllRecipientFloors r r := fun _ => le_rfl
      have hswap : AllRecipientFloors r (r ∘ Equiv.swap i j) :=
        (hInv (Equiv.swap i j) r).mpr hsat
      have hbad := hswap j
      simp only [Function.comp_apply, Equiv.swap_apply_right] at hbad
      linarith
    · have hsat : AllRecipientFloors r r := fun _ => le_rfl
      have hswap : AllRecipientFloors r (r ∘ Equiv.swap i j) :=
        (hInv (Equiv.swap i j) r).mpr hsat
      have hbad := hswap i
      simp only [Function.comp_apply, Equiv.swap_apply_left] at hbad
      linarith
  · intro hconst σ w
    constructor
    · intro h i
      have h1 := h (σ.symm i)
      simp only [Function.comp_apply, Equiv.apply_symm_apply] at h1
      rw [hconst i (σ.symm i)]
      exact h1
    · intro h i
      simp only [Function.comp_apply]
      rw [hconst i (σ i)]
      exact h (σ i)

/-- On single-unit transfers above a uniform baseline, the bearer-indexed floor
`RecipientFloor a (baseline + 1)` coincides identically with Hall-marriage
non-fungible unit redress `UnitRedress a r`. -/
theorem recipientFloor_unitTransfer_iff_unitRedress
    {n : ℕ} (baseline : ℚ) (a r : Fin n) :
    RecipientFloor a (baseline + 1) (unitTransfer baseline r) ↔
      HallMarriageNonFungibleAllocationBoundary.UnitRedress a r := by
  rw [HallMarriageNonFungibleAllocationBoundary.unit_redress_iff]
  unfold RecipientFloor unitTransfer grantTo
  by_cases h : a = r
  · subst h
    rw [ite_eq_left rfl]
    exact ⟨fun _ => rfl, fun _ => le_rfl⟩
  · constructor
    · intro hle
      rw [ite_eq_right h, add_zero] at hle
      linarith
    · intro hEq
      exact False.elim (h hEq.symm)

/-- Recipient-Indexed Fidelity Criterion:
For `n ≥ 2`, distinct victim `a ≠ b`, and any baseline level, imposing the explicit
bearer-indexed floor `w a ≥ baseline + 1`:
1. strictly breaks permutation symmetry on the victim-redressed world,
2. accepts victim-directed redress while rejecting bystander substitution,
3. matches `HallMarriageNonFungibleAllocationBoundary.UnitRedress` across all recipients,
4. uniquely selects the injured bearer `a`. -/
theorem recipient_indexed_floor_uniquely_breaks_swap_symmetry
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (baseline : ℚ) :
    let floor := baseline + 1
    let wVictim := unitTransfer baseline a
    let wBystander := unitTransfer baseline b
    (¬ ∀ σ : Equiv.Perm (Fin n),
        RecipientFloor a floor (wVictim ∘ σ) ↔ RecipientFloor a floor wVictim) ∧
    RecipientFloor a floor wVictim ∧
    ¬ RecipientFloor a floor wBystander ∧
    (∀ r : Fin n,
        RecipientFloor a floor (unitTransfer baseline r) ↔
          HallMarriageNonFungibleAllocationBoundary.UnitRedress a r) ∧
    (∃! r : Fin n, RecipientFloor a floor (unitTransfer baseline r)) := by
  have _ := hn
  dsimp only
  have hwa : baseline + 1 ≤ unitTransfer baseline a a := by
    unfold unitTransfer grantTo
    rw [ite_eq_left rfl]
  have hwb : unitTransfer baseline a b < baseline + 1 := by
    simp only [unitTransfer, grantTo, ite_eq_right hab.symm, add_zero]
    linarith
  have hbreak :=
    recipientFloor_breaks_swap_symmetry (a := a) (b := b) (r_a := baseline + 1)
      (w := unitTransfer baseline a) hwa hwb
  have hiff : ∀ r : Fin n,
      RecipientFloor a (baseline + 1) (unitTransfer baseline r) ↔
        HallMarriageNonFungibleAllocationBoundary.UnitRedress a r :=
    recipientFloor_unitTransfer_iff_unitRedress baseline a
  have hnbyst : ¬ RecipientFloor a (baseline + 1) (unitTransfer baseline b) := by
    rw [hiff b, HallMarriageNonFungibleAllocationBoundary.unit_redress_iff]
    exact hab.symm
  have huniq : ∃! r : Fin n, RecipientFloor a (baseline + 1) (unitTransfer baseline r) := by
    refine ⟨a, hbreak.1, fun r hr => ?_⟩
    exact (HallMarriageNonFungibleAllocationBoundary.unit_redress_iff a r).mp ((hiff r).mp hr)
  exact ⟨hbreak.2.2, hbreak.1, hnbyst, hiff, huniq⟩

/-- Generalization of `HallMarriageNonFungibleAllocationBoundary.total_cannot_recognize_redress`
from two-bearer sums to arbitrary `n ≥ 2` and every permutation-invariant aggregate
functional `F`: no anonymous functional and decision predicate can recognize `UnitRedress`. -/
theorem anonymous_functional_cannot_recognize_unit_redress
    {n : ℕ} (hn : 2 ≤ n) (a b : Fin n) (hab : a ≠ b) (baseline : ℚ) :
    ¬ ∃ (F : (Fin n → ℚ) → ℚ) (P : ℚ → Prop),
      PermutationInvariant F ∧
      ∀ r : Fin n, P (F (unitTransfer baseline r)) ↔
        HallMarriageNonFungibleAllocationBoundary.UnitRedress a r := by
  have _ := hn
  classical
  rintro ⟨F, P, hInv, hTest⟩
  have hobs : F (unitTransfer baseline a) = F (unitTransfer baseline b) :=
    (anonymous_aggregate_blind_to_transfer_redirection hInv
      (base := fun _ => baseline) (a := a) (b := b) rfl 1).symm
  refine ModalAndOntology.no_bool_classifier_of_fiber_separation
    (obs := fun r => F (unitTransfer baseline r))
    (P := HallMarriageNonFungibleAllocationBoundary.UnitRedress a)
    (x := a) (y := b) hobs
    ((HallMarriageNonFungibleAllocationBoundary.unit_redress_iff a a).mpr rfl)
    (fun h => hab.symm ((HallMarriageNonFungibleAllocationBoundary.unit_redress_iff a b).mp h))
    ⟨fun score => decide (P score), fun r => ?_⟩
  simpa only [decide_eq_true_eq] using hTest r

/-- Real-valued cast compatibility with `HallMarriageNonFungibleAllocationBoundary.unitOutcome`. -/
theorem unitTransfer_cast_eq_unitOutcome {n : ℕ} (baseline : ℚ) (r i : Fin n) :
    ((unitTransfer baseline r i : ℚ) : ℝ) =
      HallMarriageNonFungibleAllocationBoundary.unitOutcome (baseline : ℝ) r i := by
  unfold unitTransfer grantTo HallMarriageNonFungibleAllocationBoundary.unitOutcome
  by_cases h : i = r
  · simp only [ite_eq_left h, Rat.cast_add, Rat.cast_one]
  · simp only [ite_eq_right h, add_zero]

/-- For every permutation-invariant aggregate objective `F`, unconstrained maximization accepts
every bystander `b ≠ a` (leaving `a`'s unit claim unrepaired), whereas imposing the explicit
recipient-indexed floor `RecipientFloor a (baseline + 1)` makes maximization over `Fin n`
coincide identically with `HallMarriageNonFungibleAllocationBoundary.UnitRedress`. -/
theorem constrained_anonymous_maximization_separates_redress
    {n : ℕ} {F : (Fin n → ℚ) → ℚ} (hF : PermutationInvariant F)
    (a b : Fin n) (hab : a ≠ b) (baseline : ℚ) :
    (HallMarriageNonFungibleAllocationBoundary.Maximizes
        (Finset.univ : Finset (Fin n))
        (fun target => (F (unitTransfer baseline target) : ℝ)) b ∧
      ¬ HallMarriageNonFungibleAllocationBoundary.UnitRedress a b) ∧
    (∀ r : Fin n,
      HallMarriageNonFungibleAllocationBoundary.Maximizes
        (Finset.univ.filter fun target : Fin n =>
          RecipientFloor a (baseline + 1) (unitTransfer baseline target))
        (fun target => (F (unitTransfer baseline target) : ℝ)) r ↔
        HallMarriageNonFungibleAllocationBoundary.UnitRedress a r) := by
  have hconst : ∀ target : Fin n,
      F (unitTransfer baseline target) = F (unitTransfer baseline a) := fun target =>
    anonymous_aggregate_blind_to_transfer_redirection hF
      (base := fun _ => baseline) (a := a) (b := target) rfl 1
  refine ⟨⟨⟨Finset.mem_univ b, fun target _ => ?_⟩, ?_⟩, fun r => ?_⟩
  · dsimp only
    rw [hconst target, hconst b]
  · rw [HallMarriageNonFungibleAllocationBoundary.unit_redress_iff]
    exact hab.symm
  · unfold HallMarriageNonFungibleAllocationBoundary.Maximizes
    simp only [Finset.mem_filter, Finset.mem_univ, true_and,
      recipientFloor_unitTransfer_iff_unitRedress]
    constructor
    · exact And.left
    · intro hr
      refine ⟨hr, fun target _ => ?_⟩
      rw [hconst target, hconst r]

/-- Direct link to the two-bearer real-sum impossibility in
`HallMarriageNonFungibleAllocationBoundary.total_cannot_recognize_redress`. -/
theorem real_total_cannot_recognize_redress_from_rat (baseline : ℚ) :
    ¬ ∃ judge : ℝ → Prop, ∀ r : Bool,
      judge (∑ p, HallMarriageNonFungibleAllocationBoundary.unitOutcome (baseline : ℝ) r p) ↔
        HallMarriageNonFungibleAllocationBoundary.UnitRedress false r := by
  rintro ⟨judge, hJudge⟩
  refine ModalAndOntology.no_functional_of_fiber_separation
    (obs := fun r : Bool =>
      ∑ p, HallMarriageNonFungibleAllocationBoundary.unitOutcome (baseline : ℝ) r p)
    (target := HallMarriageNonFungibleAllocationBoundary.UnitRedress false)
    (x := false) (y := true) ?_ ?_ ⟨judge, fun r => propext (hJudge r)⟩
  · simp only [HallMarriageNonFungibleAllocationBoundary.unitOutcome_total]
  · simp [HallMarriageNonFungibleAllocationBoundary.unit_redress_iff]

end RecipientIndexedFidelityAndHallBridge

end DDF.FrontierDiscovery.PersonalFidelityVsImpersonalAggregation
