import DeckLocal.CoreBoundMoments
import Mathlib.RingTheory.MvPolynomial.Symmetric.NewtonIdentities
import Mathlib.RingTheory.Polynomial.Vieta

/-! A quantitative separation bound in terms of edge changes. Matching
directed cards through size k+2 recover the full multiset of paired endpoint
degree colors on k or fewer deleted edges after common terms are removed. -/

namespace DeckLocal.CoreBound

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

private theorem newton {ι : Type*} [Fintype ι] (v : ι → ℤ) (j : ℕ) :
    (j : ℤ) * MvPolynomial.eval v (MvPolynomial.esymm ι ℤ j) =
      (-1 : ℤ)^(j+1) * ∑ p ∈ (antidiagonal j).filter (fun p => p.1 < j),
        (-1 : ℤ)^p.1 * MvPolynomial.eval v (MvPolynomial.esymm ι ℤ p.1) * ∑ i, v i^p.2 := by
  simpa only [MvPolynomial.psum, map_mul, map_sum, map_pow, map_one, map_neg, map_natCast,
    MvPolynomial.eval_X] using congrArg (MvPolynomial.eval v) (MvPolynomial.mul_esymm_eq_sum ι ℤ j)

private theorem negRoots (m : Multiset ℤ) :
    (m.map fun z => Polynomial.X + Polynomial.C z).prod.roots = m.map Neg.neg := by
  simpa only [Multiset.map_map, Function.comp_def, map_neg, sub_neg_eq_add] using
    Polynomial.roots_multiset_prod_X_sub_C (m.map Neg.neg)

/-- Newton identities determine a multiset of m nonnegative integers from its
first m power sums. Equal values, including zero, may occur with multiplicity. -/
theorem multiset_eq_of_powers {ι κ : Type*} [Fintype ι] [Fintype κ]
    (x : ι → ℕ) (y : κ → ℕ) (same : Fintype.card ι = Fintype.card κ)
    (powers : ∀ j ≤ Fintype.card ι, (∑ i, x i^j) = ∑ i, y i^j) :
    (univ.val.map x) = (univ.val.map y) := by
  classical
  let f (i : ι) : ℤ := x i
  let g (i : κ) : ℤ := y i
  have ipow (j) (hj : j ≤ Fintype.card ι) : (∑ i, f i^j) = ∑ i, g i^j := by
    dsimp [f, g]
    exact_mod_cast powers j hj
  have elem (j) (hj : j ≤ Fintype.card ι) :
      MvPolynomial.eval f (MvPolynomial.esymm ι ℤ j) =
        MvPolynomial.eval g (MvPolynomial.esymm κ ℤ j) := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      rcases j.eq_zero_or_pos with rfl | pos
      · simp
      have nz : (j : ℤ) ≠ 0 := by exact_mod_cast pos.ne'
      apply mul_left_cancel₀ nz
      rw [newton, newton]
      congr 1
      apply sum_congr rfl
      intro p hp
      obtain ⟨diag,sm⟩ := mem_filter.mp hp
      have sum := mem_antidiagonal.mp diag
      rw [ih _ sm (by omega), ipow _ (by omega)]
  let A := (univ : Finset ι).val.map f
  let B := (univ : Finset κ).val.map g
  have e (j) (hj : j ≤ Fintype.card ι) : A.esymm j = B.esymm j := by
    have ef := MvPolynomial.aeval_esymm_eq_multiset_esymm ι ℤ j f
    have eg := MvPolynomial.aeval_esymm_eq_multiset_esymm κ ℤ j g
    exact ef.symm.trans ((elem j hj).trans eg)
  have poly : (A.map fun z => Polynomial.X + Polynomial.C z).prod =
      (B.map fun z => Polynomial.X + Polynomial.C z).prod := by
    rw [Multiset.prod_X_add_C_eq_sum_esymm, Multiset.prod_X_add_C_eq_sum_esymm]
    have ha : A.card = Fintype.card ι := by simp [A]
    have hb : B.card = Fintype.card ι := by simp [B, same]
    rw [ha,hb]
    apply sum_congr rfl
    intro j hj
    rw [e j (by have := mem_range.mp hj; omega)]
  have z := congrArg Polynomial.roots poly
  rw [negRoots, negRoots] at z
  have ze : A = B := Multiset.map_injective neg_injective z
  apply Multiset.map_injective (f := Int.ofNat) (fun _ _ h => Int.ofNat.inj h)
  simpa only [A, B, f, g, Multiset.map_map, Function.comp_def, Int.ofNat_eq_natCast] using ze

variable {α : Type*} [Fintype α]

/-- Directed entries occupied in r and absent from s, on a common labelling. -/
def changes (r s : α → α → Prop) [DecidableRel r] [DecidableRel s] : Finset (α × α) :=
  univ.filter fun p => r p.1 p.2 ∧ ¬ s p.1 p.2

private def common (r s : α → α → Prop) [DecidableRel r] [DecidableRel s] : Finset (α × α) :=
  univ.filter fun p => r p.1 p.2 ∧ s p.1 p.2

private theorem sum_parts (r s : α → α → Prop) [DecidableRel r] [DecidableRel s]
    (weight : α × α → ℕ) :
    (∑ x, ∑ y, if r x y then weight (x,y) else 0) =
      (∑ e ∈ changes r s, weight e) + ∑ e ∈ common r s, weight e := by
  classical
  simp only [changes, common, sum_filter, ← sum_add_distrib, Fintype.sum_prod_type]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  by_cases h : r x y <;> by_cases g : s x y <;> simp [h,g]

private theorem sum_changed {n : ℕ} (B k : ℕ) {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s]
    (colors : ∀ x, outDeg r x = outDeg s x ∧ inDeg r x = inDeg s x)
    (hd : ∀ j ≤ k+2, SameDeck r s j) :
    (∑ e ∈ changes r s, degreeCode B r e.1 e.2 ^ k) =
      ∑ e ∈ changes s r, degreeCode B r e.1 e.2 ^ k := by
  let W (e : Fin n × Fin n) := degreeCode B r e.1 e.2 ^ k
  have cod (x y) : degreeCode B s x y = degreeCode B r x y := by
    simp only [degreeCode, (colors x).1, (colors x).2, (colors y).1, (colors y).2]
  have both : common s r = common r s := by ext p; simp [common, and_comm]
  have h := degreeCode_moment B hd
  simp only [cod] at h
  change (∑ x, ∑ y, if r x y then W (x,y) else 0) =
    (∑ x, ∑ y, if s x y then W (x,y) else 0) at h
  rw [sum_parts r s, sum_parts s r, both] at h
  exact Nat.add_right_cancel h

private theorem map_subtype {α β : Type*} [Fintype α] (A : Finset α) (f : α → β) :
    ((univ : Finset A).val.map fun i => f i.val) = A.val.map f := by
  classical
  simpa [Subtype.restrict_def, Finset.filter_mem_eq_inter] using
    univ_val_map_subtype_restrict f (· ∈ A)

/-- If degrees align vertex by vertex, removing the common edges from the
two edge-code multisets leaves identical multisets whenever one changed side
has at most k edges and the decks agree through k+2. -/
theorem changed_codes_eq {n k : ℕ} (B : ℕ) {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s]
    (colors : ∀ x, outDeg r x = outDeg s x ∧ inDeg r x = inDeg s x)
    (hd : ∀ j ≤ k+2, SameDeck r s j) (near : (changes r s).card ≤ k) :
    (changes r s).val.map (fun e => degreeCode B r e.1 e.2) =
      (changes s r).val.map (fun e => degreeCode B r e.1 e.2) := by
  let C (e : Fin n × Fin n) := degreeCode B r e.1 e.2
  let A := changes r s
  let D := changes s r
  have powSum (j) (hj : j ≤ k) :
      (∑ i : A, C i.val ^ j) = ∑ i : D, C i.val ^ j := by
    rw [univ_eq_attach A, univ_eq_attach D, Finset.sum_attach A (fun i => C i^j),
      Finset.sum_attach D (fun i => C i^j)]
    exact sum_changed B j colors (fun j' hj' => hd j' (by omega))
  have same := powSum 0 (Nat.zero_le _)
  simp only [pow_zero, sum_const, card_univ, nsmul_eq_mul, mul_one] at same
  have H := multiset_eq_of_powers (fun i : A => C i.val) (fun i : D => C i.val)
    same (fun j hj => powSum j (hj.trans (by simpa [A] using near)))
  simpa only [map_subtype] using H

#print axioms changed_codes_eq

end DeckLocal.CoreBound
