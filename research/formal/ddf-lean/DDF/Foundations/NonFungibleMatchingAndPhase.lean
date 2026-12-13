import DDF.Foundations.ModalAndOntology
import Cslib.Logics.LinearLogic.CLL.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Group.Abs
import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Combinatorics.Hall.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Data.Finset.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Int.Cast.Defs
import Mathlib.Data.Multiset.Count
import Mathlib.Data.Multiset.Filter
import Mathlib.Data.Multiset.Fold
import Mathlib.Data.Nat.Cast.Defs
import Mathlib.Data.Sum.Basic
import Mathlib.Logic.Equiv.Basic
import Mathlib.Order.Monotone.Monovary
import Mathlib.Tactic.Abel

/-!
# Non-fungible matching, Girard integer phase spaces, and 1D cut telescoping

This foundational module provides three reusable combinatorial and logical engines:

1. **Parametric integer phase-space semantics for classical linear logic (`IntPhase`,
   `PoleMode`, `IntPhase.sound`)**: A unified three-point phase lattice (`empty`, `elem x`,
   `all`) parameterized by the pole `{0}` (`PoleMode.exactZero`, where `elem x` denotes the
   singleton `{x}`) or the nonnegative ray `{z : ℤ | 0 ≤ z}` (`PoleMode.nonnegRay`, where
   `elem x` denotes the upper ray `[x, ∞)`). A single soundness theorem covers all rules of
   Cslib's one-sided CLL sequent calculus (including arbitrary cuts and both exponentials)
   for both poles simultaneously.

2. **Hall non-fungible matching core and deficiency theory (`HallFeasible`, `HallCondition`,
   `hallDeficiency`, `disjoint_union_eligible`)**: Exact characterization of injective and
   bijective eligible matchings via Hall's marriage theorem, subset and global deficiency,
   pigeonhole and no-cloning obstructions, and disjoint-pool and block-component
   decompositions with tight external stock bounds.

3. **Fiber-multiset bijection assembly, sorted enumeration, and 1D cut-distance telescoping
   (`imageMultiset`, `exists_equiv_of_imageMultiset_eq`, `sortedEnumeration`,
   `leftCutIndicator`, `cut_telescoping_distance`)**: Characterization of label-preserving
   bijections via image multisets, monotone re-indexing and co-monotonic (`Monovary`)
   matchings on finite types, and 1D cut-telescoping identities over any linearly ordered
   additive commutative group (covering both `ℤ` and `ℝ`).
-/

namespace DDF.Foundations.NonFungibleMatchingAndPhase

open scoped BigOperators

/-! ## Section 1: Parametric Girard CLL phase-space soundness engine -/

section PhaseSemantics

open Cslib.Logic.CLL

/-- Pole choice for integer Girard phase spaces: exact zero balance `{0}` or the nonnegative
ray `{z : ℤ | 0 ≤ z}`. -/
inductive PoleMode where
  | exactZero
  | nonnegRay
  deriving DecidableEq

/-- Membership in the selected integer pole. -/
def PoleMode.inPole : PoleMode → ℤ → Prop
  | .exactZero, z => z = 0
  | .nonnegRay, z => 0 ≤ z

/-- Facts of the integer phase space: the bottom fact (`empty`), a principal fact indexed by
an integer (`elem val`, representing `{val}` under `exactZero` and `[val, ∞)` under
`nonnegRay`), or the top fact (`all`). -/
inductive IntPhase where
  | empty
  | elem (val : ℤ)
  | all
  deriving DecidableEq

namespace IntPhase

/-- Set membership of an integer in a phase fact under the selected pole mode. -/
def contains (m : PoleMode) : IntPhase → ℤ → Prop
  | .empty, _ => False
  | .elem a, x =>
    match m with
    | .exactZero => a = x
    | .nonnegRay => a ≤ x
  | .all, _ => True

/-- Phase-space linear negation (orthogonal complement relative to the pole). -/
def neg : IntPhase → IntPhase
  | .empty => .all
  | .elem x => .elem (-x)
  | .all => .empty

/-- Multiplicative disjunction (`⅋`) on integer phases. -/
def par : IntPhase → IntPhase → IntPhase
  | .all, _ | _, .all => .all
  | .empty, _ | _, .empty => .empty
  | .elem x, .elem y => .elem (x + y)

instance : Std.Commutative par where
  comm a b := by cases a <;> cases b <;> simp [par, add_comm]

instance : Std.Associative par where
  assoc a b c := by cases a <;> cases b <;> cases c <;> simp [par, add_assoc]

/-- Multiplicative conjunction (`⊗`), defined by De Morgan duality from `par` and `neg`. -/
def tensor (a b : IntPhase) : IntPhase :=
  neg (par a.neg b.neg)

/-- Mode-dependent additive join of two principal facts. -/
def joinVal (m : PoleMode) (x y : ℤ) : IntPhase :=
  match m with
  | .exactZero => if x = y then .elem x else .all
  | .nonnegRay => .elem (min x y)

/-- Additive disjunction (`⊕`) on integer phases. -/
def join (m : PoleMode) : IntPhase → IntPhase → IntPhase
  | .all, _ | _, .all => .all
  | .empty, x | x, .empty => x
  | .elem x, .elem y => joinVal m x y

/-- Additive conjunction (`&`), defined by De Morgan duality from `join` and `neg`. -/
def meet (m : PoleMode) (a b : IntPhase) : IntPhase :=
  neg (join m a.neg b.neg)

/-- Mode-dependent exponential `ʔ` on a principal fact. -/
def questVal (m : PoleMode) (x : ℤ) : IntPhase :=
  match m with
  | .exactZero => if x = 0 then .elem 0 else .all
  | .nonnegRay => if 0 ≤ x then .elem 0 else .all

/-- Why-not exponential (`ʔ`) on integer phases. -/
def quest (m : PoleMode) : IntPhase → IntPhase
  | .empty => .elem 0
  | .all => .all
  | .elem x => questVal m x

/-- Of-course exponential (`!`), defined by De Morgan duality from `quest` and `neg`. -/
def bang (m : PoleMode) (a : IntPhase) : IntPhase :=
  neg (quest m a.neg)

/-- Mode-dependent validity predicate on principal values: a principal fact contains `0`
iff `x = 0` under `exactZero` and `x ≤ 0` (equivalently `0 ≤ -x`) under `nonnegRay`. -/
def ValidVal (m : PoleMode) (x : ℤ) : Prop :=
  match m with
  | .exactZero => x = 0
  | .nonnegRay => x ≤ 0

/-- Sequent validity in the integer phase space: membership of the monoid unit `0`. -/
def Valid (m : PoleMode) : IntPhase → Prop
  | .empty => False
  | .elem x => ValidVal m x
  | .all => True

@[simp] theorem neg_neg (a : IntPhase) : a.neg.neg = a := by
  cases a <;> simp [neg]

@[simp] theorem par_unit (a : IntPhase) : par a (.elem 0) = a := by
  cases a <;> simp [par]

@[simp] theorem unit_par (a : IntPhase) : par (.elem 0) a = a := by
  cases a <;> simp [par]

@[simp] theorem par_all (a : IntPhase) : par a .all = .all := by
  cases a <;> simp [par]

@[simp] theorem all_par (a : IntPhase) : par .all a = .all := by
  cases a <;> simp [par]

@[simp] theorem tensor_elem (x y : ℤ) : tensor (.elem x) (.elem y) = .elem (x + y) := by
  simp only [tensor, neg, par]
  congr 1
  omega

/-- Validity is equivalent to containing the additive identity `0` in both pole modes. -/
theorem valid_iff_contains_zero (m : PoleMode) (a : IntPhase) :
    a.Valid m ↔ a.contains m 0 := by
  cases a <;> cases m <;> rfl

/-- Girard polar duality: `y` belongs to `a.neg` iff every `x` in `a` pairs with `y` inside
the pole. -/
theorem polar (m : PoleMode) (a : IntPhase) (y : ℤ) :
    a.neg.contains m y ↔ ∀ x, a.contains m x → m.inPole (x + y) := by
  cases a with
  | empty => cases m <;> simp [neg, contains]
  | elem n =>
    cases m with
    | exactZero =>
      simp only [neg, contains, PoleMode.inPole]
      constructor
      · intro h x hx
        omega
      · intro h
        have := h n rfl
        omega
    | nonnegRay =>
      simp only [neg, contains, PoleMode.inPole]
      constructor
      · intro h x hx
        omega
      · intro h
        have := h n le_rfl
        omega
  | all =>
    cases m with
    | exactZero =>
      simp only [neg, contains, PoleMode.inPole, true_implies, false_iff]
      intro h
      have := h (-y - 1)
      omega
    | nonnegRay =>
      simp only [neg, contains, PoleMode.inPole, true_implies, false_iff]
      intro h
      have := h (-y - 1)
      omega

/-- Interpretation of a Cslib CLL proposition in the integer phase space. -/
def value (m : PoleMode) {K : Type*} (v : K → ℤ) : Proposition K → IntPhase
  | .atom k => .elem (v k)
  | .atomDual k => .elem (-v k)
  | .one | .bot => .elem 0
  | .top => .all
  | .zero => .empty
  | .tensor a b => tensor (value m v a) (value m v b)
  | .parr a b => par (value m v a) (value m v b)
  | .oplus a b => join m (value m v a) (value m v b)
  | .with a b => meet m (value m v a) (value m v b)
  | .quest a => quest m (value m v a)
  | .bang a => bang m (value m v a)

@[simp] theorem value_dual (m : PoleMode) {K : Type*} (v : K → ℤ) (a : Proposition K) :
    value m v a.dual = (value m v a).neg := by
  induction a <;>
    simp_all only [Proposition.dual, value, tensor, meet, bang, neg_neg] <;>
    simp [neg]

/-- Interpretation of a one-sided sequent by folding `par` over the multiset of formulas. -/
def context (m : PoleMode) {K : Type*} (v : K → ℤ) (Γ : Sequent K) : IntPhase :=
  (Γ.map (value m v)).fold par (.elem 0)

@[simp] theorem context_zero (m : PoleMode) {K : Type*} (v : K → ℤ) :
    context m v 0 = .elem 0 := rfl

@[simp] theorem context_cons (m : PoleMode) {K : Type*} (v : K → ℤ)
    (a : Proposition K) (Γ : Sequent K) :
    context m v (a ::ₘ Γ) = par (value m v a) (context m v Γ) := by
  simp [context]

@[simp] theorem context_add (m : PoleMode) {K : Type*} (v : K → ℤ) (Γ Δ : Sequent K) :
    context m v (Γ + Δ) = par (context m v Γ) (context m v Δ) := by
  simpa [context] using Multiset.fold_add par (.elem 0) (.elem 0)
    (Γ.map (value m v)) (Δ.map (value m v))

/-- Permuting a list of formulas preserves its sequent phase value. -/
theorem context_perm (m : PoleMode) {K : Type*} (v : K → ℤ)
    {xs ys : List (Proposition K)} (h : xs.Perm ys) :
    context m v (xs : Sequent K) = context m v (ys : Sequent K) :=
  congrArg (context m v) (Multiset.coe_eq_coe.mpr h)

/-- Folding a multiset of principal-valued formulas sums their integer charges. -/
theorem context_map_elem (m : PoleMode) {A K : Type*} (v : K → ℤ)
    (f : A → Proposition K) (q : A → ℤ) (s : Multiset A)
    (h : ∀ a ∈ s, value m v (f a) = .elem (q a)) :
    context m v (s.map f) = .elem ((s.map q).sum) := by
  induction s using Multiset.induction_on with
  | empty => rfl
  | cons a s ih =>
    simp only [Multiset.map_cons, context_cons, Multiset.sum_cons]
    rw [h a (Multiset.mem_cons_self a s),
      ih (fun b hb => h b (Multiset.mem_cons_of_mem hb))]
    rfl

/-- Tensor product of positive atoms from a list, with multiplicative unit `1` for `[]`. -/
def atomTensor {K : Type*} : List K → Proposition K
  | [] => .one
  | k :: ks => .tensor (.atom k) (atomTensor ks)

/-- The phase value of `atomTensor ks` is the principal fact of its summed atom charges. -/
theorem value_atomTensor (m : PoleMode) {K : Type*} (v : K → ℤ) (ks : List K) :
    value m v (atomTensor ks) = .elem ((ks.map v).sum) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    simp only [atomTensor, value, ih, tensor_elem, List.map_cons, List.sum_cons]

private theorem identity_valid (m : PoleMode) (a : IntPhase) : (par a a.neg).Valid m := by
  cases a <;> cases m <;> simp [par, neg, Valid, ValidVal]

private theorem cut_valid (m : PoleMode) (a g d : IntPhase)
    (hp : (par a g).Valid m) (hq : (par a.neg d).Valid m) :
    (par g d).Valid m := by
  cases m <;> cases a <;> cases g <;> cases d <;>
    simp_all [par, neg, Valid, ValidVal] <;> omega

private theorem tensor_valid (m : PoleMode) (a b g d : IntPhase)
    (hp : (par a g).Valid m) (hq : (par b d).Valid m) :
    (par (tensor a b) (par g d)).Valid m := by
  cases g with
  | all => simp [par_all, Valid]
  | empty =>
    cases a <;> simp_all [par, Valid]
    cases b <;> cases d <;> simp_all [par, tensor, neg, Valid]
  | elem u =>
    cases d with
    | all => simp [par_all, Valid]
    | empty =>
      cases b <;> simp_all [par, Valid]
      cases a <;> simp_all [par, tensor, neg, Valid]
    | elem v =>
      cases a <;> cases b <;> cases m <;>
        simp_all [par, tensor, neg, Valid, ValidVal] <;> omega

private theorem join_valid (m : PoleMode) (a b g : IntPhase)
    (h : (par a g).Valid m ∨ (par b g).Valid m) :
    (par (join m a b) g).Valid m := by
  cases a with
  | all => simp [join, all_par, Valid]
  | empty =>
    cases b <;> cases g <;> simp_all [par, join, Valid]
  | elem x =>
    cases b with
    | all => simp [join, all_par, Valid]
    | empty => cases g <;> simp_all [par, join, Valid]
    | elem y =>
      cases g with
      | all => simp [par_all, Valid]
      | empty => simp [par, Valid] at h
      | elem z =>
        cases m with
        | exactZero =>
          simp only [par, Valid, ValidVal] at h
          by_cases hxy : x = y
          · subst hxy
            simp only [join, joinVal, ite_true, par, Valid, ValidVal]
            omega
          · simp [join, joinVal, ite_eq_right hxy, all_par, Valid]
        | nonnegRay =>
          simp only [par, join, joinVal, Valid, ValidVal] at h ⊢
          omega

private theorem meet_valid (m : PoleMode) (a b g : IntPhase)
    (hp : (par a g).Valid m) (hq : (par b g).Valid m) :
    (par (meet m a b) g).Valid m := by
  cases a with
  | empty =>
    cases g with
    | all => simp [par_all, Valid]
    | empty => simp [par, Valid] at hp
    | elem z => simp [par, Valid] at hp
  | all =>
    cases b <;> cases g <;> simp_all [meet, join, neg, par, Valid]
  | elem x =>
    cases b with
    | empty =>
      cases g with
      | all => simp [par_all, Valid]
      | empty => simp [par, Valid] at hq
      | elem z => simp [par, Valid] at hq
    | all => cases g <;> simp_all [meet, join, neg, par, Valid]
    | elem y =>
      cases g with
      | all => simp [par_all, Valid]
      | empty => simp [par, Valid] at hp
      | elem z =>
        cases m with
        | exactZero =>
          simp only [par, Valid, ValidVal] at hp hq
          have hxy : x = y := by omega
          subst hxy
          simp [meet, join, joinVal, neg, par, Valid, ValidVal, hp]
        | nonnegRay =>
          simp only [par, meet, join, joinVal, neg, Valid, ValidVal] at hp hq ⊢
          omega

theorem quest_shape (m : PoleMode) (a : IntPhase) :
    quest m a = .elem 0 ∨ quest m a = .all := by
  cases a with
  | empty => exact Or.inl rfl
  | all => exact Or.inr rfl
  | elem x =>
    cases m with
    | exactZero =>
      by_cases hx : x = 0
      · exact Or.inl (by dsimp only [quest, questVal]; exact ite_eq_left hx)
      · exact Or.inr (by dsimp only [quest, questVal]; exact ite_eq_right hx)
    | nonnegRay =>
      by_cases hx : 0 ≤ x
      · exact Or.inl (by dsimp only [quest, questVal]; exact ite_eq_left hx)
      · exact Or.inr (by dsimp only [quest, questVal]; exact ite_eq_right hx)

private theorem allQuest_context_shape (m : PoleMode) {K : Type*} (v : K → ℤ)
    (Γ : Sequent K) (h : Γ.allQuest) :
    context m v Γ = .elem 0 ∨ context m v Γ = .all := by
  induction Γ using Multiset.induction_on with
  | empty => exact Or.inl rfl
  | cons a Γ ih =>
    simp only [Sequent.allQuest, Multiset.map_cons, Multiset.fold_cons_left,
      Bool.and_eq_true] at h
    obtain ⟨ha, hΓ⟩ := h
    cases a <;> try contradiction
    rename_i b
    rw [context_cons, value]
    rcases quest_shape m (value m v b) with hq | hq <;>
      rcases ih hΓ with hg | hg <;>
      simp [hq, hg, par]

private theorem quest_valid (m : PoleMode) (a g : IntPhase)
    (h : (par a g).Valid m) : (par (quest m a) g).Valid m := by
  cases a with
  | empty => cases g <;> simp_all [par, quest, Valid]
  | all => simp [quest, all_par, Valid]
  | elem x =>
    cases g with
    | all => simp [par_all, Valid]
    | empty => simp [par, Valid] at h
    | elem y =>
      cases m with
      | exactZero =>
        simp only [par, Valid, ValidVal] at h
        by_cases hx : x = 0
        · simp only [quest, questVal, ite_eq_left hx, par, Valid, ValidVal]
          omega
        · simp [quest, questVal, ite_eq_right hx, par, Valid]
      | nonnegRay =>
        simp only [par, Valid, ValidVal] at h
        by_cases hx : 0 ≤ x
        · simp only [quest, questVal, ite_eq_left hx, par, Valid, ValidVal]
          omega
        · simp [quest, questVal, ite_eq_right hx, par, Valid]

private theorem weaken_valid (m : PoleMode) (a g : IntPhase) (hg : g.Valid m) :
    (par (quest m a) g).Valid m := by
  rcases quest_shape m a with h | h <;> rw [h]
  · simpa only [unit_par] using hg
  · simp [all_par, Valid]

private theorem contract_valid (m : PoleMode) (a g : IntPhase)
    (h : (par (quest m a) (par (quest m a) g)).Valid m) :
    (par (quest m a) g).Valid m := by
  rcases quest_shape m a with hq | hq <;> rw [hq] at h ⊢
  · simpa only [unit_par] using h
  · simp [all_par, Valid]

private theorem bang_valid (m : PoleMode) (a g : IntPhase)
    (hg : g = .elem 0 ∨ g = .all) (h : (par a g).Valid m) :
    (par (bang m a) g).Valid m := by
  rcases hg with rfl | rfl
  · rw [par_unit] at h ⊢
    cases a with
    | empty => exact False.elim h
    | all => cases m <;> simp [bang, quest, neg, Valid, ValidVal]
    | elem x =>
      cases m with
      | exactZero =>
        simp only [Valid, ValidVal] at h
        have hnx : -x = 0 := by omega
        dsimp only [bang, neg, quest, questVal]
        rw [ite_eq_left hnx]
        simp [neg, Valid, ValidVal]
      | nonnegRay =>
        simp only [Valid, ValidVal] at h
        have hnx : 0 ≤ -x := by omega
        dsimp only [bang, neg, quest, questVal]
        rw [ite_eq_left hnx]
        simp [neg, Valid, ValidVal]
  · simp [par_all, Valid]

/-- Unified soundness of Cslib's full one-sided classical linear logic sequent calculus
(covering identity, arbitrary cut, multiplicatives, additives, and both exponentials)
simultaneously for `PoleMode.exactZero` and `PoleMode.nonnegRay`. -/
theorem sound (m : PoleMode) {K : Type*} (v : K → ℤ) {Γ : Sequent K} (p : Proof Γ) :
    (context m v Γ).Valid m := by
  induction p with
  | @ax a =>
    simpa [context, Multiset.insert_eq_cons, Multiset.fold_singleton] using
      identity_valid m (value m v a)
  | cut _ _ hp hq =>
    simp only [context_cons, value_dual, context_add] at *
    exact cut_valid m _ _ _ hp hq
  | one =>
    cases m
    · rfl
    · exact le_rfl
  | bot _ ih =>
    simpa only [context_cons, value, unit_par] using ih
  | parr _ ih =>
    simpa only [context_cons, value, (inferInstance : Std.Associative par).assoc] using ih
  | tensor _ _ hp hq =>
    simp only [context_cons, context_add, value] at *
    exact tensor_valid m _ _ _ _ hp hq
  | oplus₁ _ ih =>
    rw [context_cons, value]
    exact join_valid m _ _ _ (.inl (by simpa only [context_cons] using ih))
  | oplus₂ _ ih =>
    rw [context_cons, value]
    exact join_valid m _ _ _ (.inr (by simpa only [context_cons] using ih))
  | «with» _ _ hp hq =>
    rw [context_cons, value]
    exact meet_valid m _ _ _ (by simpa only [context_cons] using hp)
      (by simpa only [context_cons] using hq)
  | top =>
    rw [context_cons]
    trivial
  | quest _ ih =>
    rw [context_cons, value]
    exact quest_valid m _ _ (by simpa only [context_cons] using ih)
  | weaken _ ih =>
    rw [context_cons, value]
    exact weaken_valid m _ _ ih
  | contract _ ih =>
    simp only [context_cons, value] at *
    exact contract_valid m _ _ ih
  | bang h _ ih =>
    rw [context_cons, value]
    exact bang_valid m _ _ (allQuest_context_shape m v _ h) (by simpa only [context_cons] using ih)

/-! ### Mode specializations for `exactZero` and `nonnegRay` -/

/-- Exact-zero validity on a principal fact is exact charge balance `x = 0`. -/
theorem valid_iff_eq_zero (x : ℤ) : (IntPhase.elem x).Valid .exactZero ↔ x = 0 :=
  Iff.rfl

/-- Nonnegative-ray validity on a principal upper ray `[x, ∞)` is `x ≤ 0`. -/
theorem valid_nonnegRay_iff_le_zero (x : ℤ) : (IntPhase.elem x).Valid .nonnegRay ↔ x ≤ 0 :=
  Iff.rfl

/-- Equivalently, validity of `[x, ∞)` under `nonnegRay` is nonnegative negated balance `0 ≤ -x`. -/
theorem valid_nonnegRay_iff_nonneg_neg (x : ℤ) :
    (IntPhase.elem x).Valid .nonnegRay ↔ 0 ≤ -x := by
  simp only [Valid, ValidVal]
  omega

/-- Exact-zero polar duality: `y` lies in `a.neg` iff `x + y = 0` for every `x` in `a`. -/
theorem polar_exactZero (a : IntPhase) (y : ℤ) :
    a.neg.contains .exactZero y ↔ ∀ x, a.contains .exactZero x → x + y = 0 :=
  polar .exactZero a y

/-- Nonnegative-ray polar duality: `y` lies in `a.neg` iff `0 ≤ x + y` for every `x` in `a`. -/
theorem polar_nonnegRay (a : IntPhase) (y : ℤ) :
    a.neg.contains .nonnegRay y ↔ ∀ x, a.contains .nonnegRay x → 0 ≤ x + y :=
  polar .nonnegRay a y

/-- Soundness specialized to the exact-zero pole `{0}`. -/
theorem sound_exactZero {K : Type*} (v : K → ℤ) {Γ : Sequent K} (p : Proof Γ) :
    (context .exactZero v Γ).Valid .exactZero :=
  sound .exactZero v p

/-- Soundness specialized to the nonnegative ray pole `{z : ℤ | 0 ≤ z}`, expressed directly
as `contains .nonnegRay _ 0`. -/
theorem sound_nonnegRay {K : Type*} (v : K → ℤ) {Γ : Sequent K} (p : Proof Γ) :
    (context .nonnegRay v Γ).contains .nonnegRay 0 :=
  (valid_iff_contains_zero .nonnegRay _).mp (sound .nonnegRay v p)

/-- Any provable sequent whose exact-zero phase value is `.elem z` satisfies `z = 0`. -/
theorem exactZero_charge_balance {K : Type*} (v : K → ℤ) {Γ : Sequent K} (p : Proof Γ)
    {z : ℤ} (h : context .exactZero v Γ = .elem z) : z = 0 := by
  have hv := sound_exactZero v p
  rw [h] at hv
  exact hv

/-- Any provable sequent whose nonnegative-ray phase value is `.elem z` satisfies `z ≤ 0`. -/
theorem nonnegRay_balance {K : Type*} (v : K → ℤ) {Γ : Sequent K} (p : Proof Γ)
    {z : ℤ} (h : context .nonnegRay v Γ = .elem z) : z ≤ 0 := by
  have hv := sound .nonnegRay v p
  rw [h] at hv
  exact hv

/-- Any provable sequent whose nonnegative-ray phase value is `.elem z` has nonnegative
negated balance `0 ≤ -z`. -/
theorem nonnegRay_nonneg_balance {K : Type*} (v : K → ℤ) {Γ : Sequent K} (p : Proof Γ)
    {z : ℤ} (h : context .nonnegRay v Γ = .elem z) : 0 ≤ -z := by
  have hz := nonnegRay_balance v p h
  omega

end IntPhase

end PhaseSemantics

/-! ## Section 2: Hall non-fungible matching core and deficiency theory -/

section HallMatching

/-- Each demand receives one eligible unit, and distinct demands consume distinct units. -/
def HallFeasible {D U : Type*} (eligible : D → Finset U) : Prop :=
  ∃ f : D → U, Function.Injective f ∧ ∀ d, f d ∈ eligible d

/-- Each demand receives an eligible unit and every stock unit is consumed. -/
def HallExhaustive {D U : Type*} (eligible : D → Finset U) : Prop :=
  ∃ f : D → U, Function.Bijective f ∧ ∀ d, f d ∈ eligible d

/-- Hall's marriage condition: every finite demand subset has at least as many collectively
eligible units as demands. -/
def HallCondition {D U : Type*} [DecidableEq U] (eligible : D → Finset U) : Prop :=
  ∀ s : Finset D, s.card ≤ (s.biUnion eligible).card

/-- Hall's marriage theorem: non-fungible single-use matching is feasible iff every finite
demand subset satisfies the neighborhood cardinality condition. -/
theorem hallFeasible_iff_hall {D U : Type*} [DecidableEq U] (eligible : D → Finset U) :
    HallFeasible eligible ↔ HallCondition eligible :=
  (Finset.all_card_le_biUnion_card_iff_exists_injective eligible).symm

/-- On finite demand and stock types, exhaustive matching is equivalent to feasible matching
plus equal total cardinalities. -/
theorem hallExhaustive_iff_hallFeasible_and_card {D U : Type*} [Fintype D] [Fintype U]
    (eligible : D → Finset U) :
    HallExhaustive eligible ↔ HallFeasible eligible ∧ Fintype.card D = Fintype.card U := by
  constructor
  · rintro ⟨f, hbij, hmem⟩
    exact ⟨⟨f, hbij.1, hmem⟩, Fintype.card_of_bijective hbij⟩
  · rintro ⟨⟨f, hinj, hmem⟩, hcard⟩
    exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hinj, hcard⟩, hmem⟩

/-- Monotonicity of matching feasibility under stock embeddings preserving eligibility. -/
theorem hallFeasible_weakening {D U V : Type*} {old : D → Finset U} {new : D → Finset V}
    (keep : U ↪ V) (preserved : ∀ d u, u ∈ old d → keep u ∈ new d)
    (h : HallFeasible old) : HallFeasible new := by
  obtain ⟨f, hinj, hmem⟩ := h
  exact ⟨keep ∘ f, keep.injective.comp hinj, fun d => preserved d _ (hmem d)⟩

/-- Hall deficiency of a finite demand subset `s`: the truncated excess of demands over
collectively eligible units. -/
def subsetDeficiency {D U : Type*} [DecidableEq U]
    (eligible : D → Finset U) (s : Finset D) : ℕ :=
  s.card - (s.biUnion eligible).card

/-- Global Hall deficiency on a finite demand domain: the maximum subset deficiency over all
subsets `s : Finset D`. -/
def hallDeficiency {D U : Type*} [Fintype D] [DecidableEq U]
    (eligible : D → Finset U) : ℕ :=
  (Finset.univ : Finset (Finset D)).sup (subsetDeficiency eligible)

theorem subsetDeficiency_le_hallDeficiency {D U : Type*} [Fintype D] [DecidableEq U]
    (eligible : D → Finset U) (s : Finset D) :
    subsetDeficiency eligible s ≤ hallDeficiency eligible :=
  Finset.le_sup (f := subsetDeficiency eligible) (Finset.mem_univ s)

theorem hallDeficiency_le_iff {D U : Type*} [Fintype D] [DecidableEq U]
    (eligible : D → Finset U) (k : ℕ) :
    hallDeficiency eligible ≤ k ↔ ∀ s : Finset D, subsetDeficiency eligible s ≤ k := by
  simp only [hallDeficiency, Finset.sup_le_iff, Finset.mem_univ, true_implies]

/-- Global Hall deficiency vanishes if and only if Hall's condition holds. -/
theorem hallDeficiency_eq_zero_iff_hall {D U : Type*} [Fintype D] [DecidableEq U]
    (eligible : D → Finset U) :
    hallDeficiency eligible = 0 ↔ HallCondition eligible := by
  rw [← Nat.le_zero, hallDeficiency_le_iff]
  simp only [Nat.le_zero, subsetDeficiency, Nat.sub_eq_zero_iff_le, HallCondition]

/-- Global Hall deficiency vanishes if and only if a feasible matching exists. -/
theorem hallDeficiency_eq_zero_iff_feasible {D U : Type*} [Fintype D] [DecidableEq U]
    (eligible : D → Finset U) :
    hallDeficiency eligible = 0 ↔ HallFeasible eligible :=
  (hallDeficiency_eq_zero_iff_hall eligible).trans (hallFeasible_iff_hall eligible).symm

/-- On a finite demand domain, the global Hall deficiency is attained by some subset. -/
theorem exists_subset_eq_hallDeficiency {D U : Type*} [Fintype D] [DecidableEq U]
    (eligible : D → Finset U) :
    ∃ s : Finset D, subsetDeficiency eligible s = hallDeficiency eligible := by
  have hne : (Finset.univ : Finset (Finset D)).Nonempty := ⟨∅, Finset.mem_univ ∅⟩
  obtain ⟨s, _, hs⟩ := Finset.exists_mem_eq_sup _ hne (subsetDeficiency eligible)
  exact ⟨s, hs.symm⟩

/-- Any subset whose cardinality exceeds its eligible neighborhood witnesses infeasibility. -/
theorem hall_witness_failure_of_subset {D U : Type*} [DecidableEq U]
    {eligible : D → Finset U} {s : Finset D}
    (h : (s.biUnion eligible).card < s.card) : ¬ HallFeasible eligible := by
  intro hfeas
  exact not_le_of_gt h ((hallFeasible_iff_hall eligible).mp hfeas s)

/-- Positive subset deficiency directly refutes Hall feasibility. -/
theorem hall_witness_failure_of_deficiency_pos {D U : Type*} [DecidableEq U]
    {eligible : D → Finset U} {s : Finset D}
    (h : 0 < subsetDeficiency eligible s) : ¬ HallFeasible eligible :=
  hall_witness_failure_of_subset (Nat.sub_pos_iff_lt.mp h)

/-- A nonempty demand subset with uniformly empty eligibility refutes feasibility. -/
theorem not_hallFeasible_of_empty_subset {D U : Type*}
    {eligible : D → Finset U} {s : Finset D}
    (hne : s.Nonempty) (hempty : ∀ d ∈ s, eligible d = ∅) : ¬ HallFeasible eligible := by
  rintro ⟨f, _, hmem⟩
  obtain ⟨d, hd⟩ := hne
  have hfd := hmem d
  rw [hempty d hd] at hfd
  exact Finset.notMem_empty _ hfd

/-- No-cloning obstruction: two distinct demands restricted to the same single unit cannot
both be satisfied by an injective matching. -/
theorem no_cloning {D U : Type*} {eligible : D → Finset U} {d₁ d₂ : D}
    (hne : d₁ ≠ d₂) (u : U) (h₁ : eligible d₁ ⊆ {u}) (h₂ : eligible d₂ ⊆ {u}) :
    ¬ HallFeasible eligible := by
  rintro ⟨f, hinj, hmem⟩
  have e₁ : f d₁ = u := Finset.mem_singleton.mp (h₁ (hmem d₁))
  have e₂ : f d₂ = u := Finset.mem_singleton.mp (h₂ (hmem d₂))
  exact hne (hinj (e₁.trans e₂.symm))

/-- Single-slot pigeonhole obstruction: if the stock type is a subsingleton, no two distinct
demands allow a non-fungible matching. -/
theorem single_slot_pigeonhole {D U : Type*} [Subsingleton U]
    {eligible : D → Finset U} {d₁ d₂ : D} (hne : d₁ ≠ d₂) :
    ¬ HallFeasible eligible := by
  rintro ⟨f, hinj, _⟩
  exact hne (hinj (Subsingleton.elim (f d₁) (f d₂)))

/-! ### Disjoint pools and block-component decompositions -/

/-- Combined eligibility across two disjoint stock pools `U₁` and `U₂`. -/
def disjointUnionEligible {D U₁ U₂ : Type*}
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (d : D) : Finset (U₁ ⊕ U₂) :=
  (e₁ d).disjSum (e₂ d)

theorem disjointUnionEligible_eq_union {D U₁ U₂ : Type*} [DecidableEq U₁] [DecidableEq U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (d : D) :
    disjointUnionEligible e₁ e₂ d =
      (e₁ d).map Function.Embedding.inl ∪ (e₂ d).map Function.Embedding.inr := by
  ext x
  cases x with
  | inl u => simp [disjointUnionEligible]
  | inr v => simp [disjointUnionEligible]

theorem biUnion_disjointUnionEligible {D U₁ U₂ : Type*} [DecidableEq U₁] [DecidableEq U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (s : Finset D) :
    s.biUnion (disjointUnionEligible e₁ e₂) =
      (s.biUnion e₁).disjSum (s.biUnion e₂) := by
  ext x
  cases x with
  | inl u => simp [disjointUnionEligible]
  | inr v => simp [disjointUnionEligible]

theorem card_biUnion_disjointUnionEligible {D U₁ U₂ : Type*} [DecidableEq U₁] [DecidableEq U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (s : Finset D) :
    (s.biUnion (disjointUnionEligible e₁ e₂)).card =
      (s.biUnion e₁).card + (s.biUnion e₂).card := by
  rw [biUnion_disjointUnionEligible, Finset.card_disjSum]

/-- Disjoint-pool Hall criterion: matching across `U₁ ⊕ U₂` is feasible iff every finite
demand subset is covered by the sum of its two pool neighborhoods. -/
theorem disjoint_union_eligible {D U₁ U₂ : Type*} [DecidableEq U₁] [DecidableEq U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) :
    HallFeasible (disjointUnionEligible e₁ e₂) ↔
      ∀ s : Finset D, s.card ≤ (s.biUnion e₁).card + (s.biUnion e₂).card := by
  rw [hallFeasible_iff_hall]
  simp only [HallCondition, card_biUnion_disjointUnionEligible]

theorem hallFeasible_disjointUnion_of_left {D U₁ U₂ : Type*}
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (h : HallFeasible e₁) :
    HallFeasible (disjointUnionEligible e₁ e₂) :=
  hallFeasible_weakening Function.Embedding.inl
    (fun _ _ hu => Finset.inl_mem_disjSum.mpr hu) h

theorem hallFeasible_disjointUnion_of_right {D U₁ U₂ : Type*}
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (h : HallFeasible e₂) :
    HallFeasible (disjointUnionEligible e₁ e₂) :=
  hallFeasible_weakening Function.Embedding.inr
    (fun _ _ hv => Finset.inr_mem_disjSum.mpr hv) h

/-- Subset deficiency lower bound on external pool neighborhood cardinality. -/
theorem subsetDeficiency_le_external_biUnion_card {D U₁ U₂ : Type*}
    [DecidableEq U₁] [DecidableEq U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (s : Finset D)
    (h : HallFeasible (disjointUnionEligible e₁ e₂)) :
    subsetDeficiency e₁ s ≤ (s.biUnion e₂).card := by
  have hHall := (disjoint_union_eligible e₁ e₂).mp h s
  unfold subsetDeficiency
  omega

/-- Subset deficiency lower bound on total finite external stock cardinality. -/
theorem subsetDeficiency_le_external_card {D U₁ U₂ : Type*}
    [DecidableEq U₁] [DecidableEq U₂] [Fintype U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂) (s : Finset D)
    (h : HallFeasible (disjointUnionEligible e₁ e₂)) :
    subsetDeficiency e₁ s ≤ Fintype.card U₂ :=
  (subsetDeficiency_le_external_biUnion_card e₁ e₂ s h).trans
    ((Finset.card_le_card (Finset.subset_univ _)).trans_eq Finset.card_univ)

/-- Global Hall deficiency lower bound on total finite external stock cardinality. -/
theorem hallDeficiency_le_external_card {D U₁ U₂ : Type*}
    [Fintype D] [DecidableEq U₁] [DecidableEq U₂] [Fintype U₂]
    (e₁ : D → Finset U₁) (e₂ : D → Finset U₂)
    (h : HallFeasible (disjointUnionEligible e₁ e₂)) :
    hallDeficiency e₁ ≤ Fintype.card U₂ :=
  (hallDeficiency_le_iff e₁ (Fintype.card U₂)).mpr fun s =>
    subsetDeficiency_le_external_card e₁ e₂ s h

/-- Tightness of the external stock bound: an external stock of `k` units admitting a feasible
combined matching exists iff every finite demand subset has internal deficiency at most `k`. -/
theorem exists_external_pool_iff_subsetDeficiency_le {D U₁ : Type*} [DecidableEq U₁]
    (e₁ : D → Finset U₁) (k : ℕ) :
    (∃ e₂ : D → Finset (Fin k), HallFeasible (disjointUnionEligible e₁ e₂)) ↔
      ∀ s : Finset D, subsetDeficiency e₁ s ≤ k := by
  constructor
  · rintro ⟨e₂, hfeas⟩ s
    simpa only [Fintype.card_fin] using subsetDeficiency_le_external_card e₁ e₂ s hfeas
  · intro hbound
    refine ⟨fun _ => Finset.univ, (disjoint_union_eligible e₁ _).mpr fun s => ?_⟩
    rcases s.eq_empty_or_nonempty with rfl | ⟨d₀, hd₀⟩
    · simp
    · have huniv : s.biUnion (fun _ : D => (Finset.univ : Finset (Fin k))) = Finset.univ := by
        ext j
        simp only [Finset.mem_biUnion, Finset.mem_univ, and_true, iff_true]
        exact ⟨d₀, hd₀⟩
      rw [huniv, Finset.card_univ, Fintype.card_fin]
      have hs := hbound s
      unfold subsetDeficiency at hs
      omega

/-- Finite-domain sharpness: a `k`-unit external pool completes internal stock iff the global
Hall deficiency is at most `k`. -/
theorem exists_external_pool_iff_hallDeficiency_le {D U₁ : Type*} [Fintype D] [DecidableEq U₁]
    (e₁ : D → Finset U₁) (k : ℕ) :
    (∃ e₂ : D → Finset (Fin k), HallFeasible (disjointUnionEligible e₁ e₂)) ↔
      hallDeficiency e₁ ≤ k :=
  (exists_external_pool_iff_subsetDeficiency_le e₁ k).trans (hallDeficiency_le_iff e₁ k).symm

/-- Block-diagonal eligibility over disjoint demand components `D₁ ⊕ D₂` and disjoint stock
pools `U₁ ⊕ U₂`. -/
def sumComponentEligible {D₁ D₂ U₁ U₂ : Type*}
    (e₁ : D₁ → Finset U₁) (e₂ : D₂ → Finset U₂) : D₁ ⊕ D₂ → Finset (U₁ ⊕ U₂)
  | .inl d => (e₁ d).map Function.Embedding.inl
  | .inr d => (e₂ d).map Function.Embedding.inr

/-- Matching feasibility decomposes cleanly across disjoint demand and stock components. -/
theorem hallFeasible_sumComponent_iff {D₁ D₂ U₁ U₂ : Type*}
    (e₁ : D₁ → Finset U₁) (e₂ : D₂ → Finset U₂) :
    HallFeasible (sumComponentEligible e₁ e₂) ↔ HallFeasible e₁ ∧ HallFeasible e₂ := by
  constructor
  · rintro ⟨f, hinj, hmem⟩
    have h₁ : ∀ d₁ : D₁, ∃ u₁ ∈ e₁ d₁, Sum.inl u₁ = f (.inl d₁) := fun d₁ =>
      Finset.mem_map.mp (hmem (.inl d₁))
    have h₂ : ∀ d₂ : D₂, ∃ u₂ ∈ e₂ d₂, Sum.inr u₂ = f (.inr d₂) := fun d₂ =>
      Finset.mem_map.mp (hmem (.inr d₂))
    let f₁ (d₁ : D₁) : U₁ := Classical.choose (h₁ d₁)
    let f₂ (d₂ : D₂) : U₂ := Classical.choose (h₂ d₂)
    have hf₁ (d₁ : D₁) : f₁ d₁ ∈ e₁ d₁ ∧ Sum.inl (f₁ d₁) = f (.inl d₁) :=
      Classical.choose_spec (h₁ d₁)
    have hf₂ (d₂ : D₂) : f₂ d₂ ∈ e₂ d₂ ∧ Sum.inr (f₂ d₂) = f (.inr d₂) :=
      Classical.choose_spec (h₂ d₂)
    refine ⟨⟨f₁, ?_, fun d₁ => (hf₁ d₁).1⟩, ⟨f₂, ?_, fun d₂ => (hf₂ d₂).1⟩⟩
    · intro a b hab
      exact Sum.inl.inj (hinj ((hf₁ a).2.symm.trans ((congrArg Sum.inl hab).trans (hf₁ b).2)))
    · intro a b hab
      exact Sum.inr.inj (hinj ((hf₂ a).2.symm.trans ((congrArg Sum.inr hab).trans (hf₂ b).2)))
  · rintro ⟨⟨f₁, hf₁, h₁⟩, ⟨f₂, hf₂, h₂⟩⟩
    refine ⟨Sum.map f₁ f₂, hf₁.sumMap hf₂, ?_⟩
    rintro (d₁ | d₂)
    · exact Finset.mem_map_of_mem Function.Embedding.inl (h₁ d₁)
    · exact Finset.mem_map_of_mem Function.Embedding.inr (h₂ d₂)

end HallMatching

/-! ## Section 3: Fiber-multiset bijection assembly, sorted enumeration, and 1D cut telescoping -/

section FiberMultisetAndSorting

/-- The unordered multiset of values taken by a function on a finite index type. -/
def imageMultiset {I α : Type*} [Fintype I] (f : I → α) : Multiset α :=
  (Finset.univ : Finset I).val.map f

@[simp] theorem imageMultiset_card {I α : Type*} [Fintype I] (f : I → α) :
    (imageMultiset f).card = Fintype.card I := by
  simp [imageMultiset]

theorem imageMultiset_count {I α : Type*} [Fintype I] [DecidableEq α]
    (f : I → α) (a : α) :
    (imageMultiset f).count a = (Finset.univ.filter fun i => f i = a).card := by
  simp only [imageMultiset, Multiset.count_map, Finset.card, Finset.filter_val,
    eq_comm (a := a)]

theorem card_fiber_eq_imageMultiset_count {I α : Type*} [Fintype I] [DecidableEq α]
    (f : I → α) (a : α) :
    Fintype.card {i : I // f i = a} = (imageMultiset f).count a := by
  rw [Fintype.card_subtype, imageMultiset_count]

/-- Re-indexing through any bijection preserves `imageMultiset`. -/
theorem imageMultiset_comp_equiv {I J α : Type*} [Fintype I] [Fintype J]
    (e : I ≃ J) (g : J → α) :
    imageMultiset (g ∘ e) = imageMultiset g := by
  unfold imageMultiset
  rw [← Multiset.map_map, Multiset.map_univ_val_equiv]

/-- Fiber-multiset bijection assembly: two functions on finite index types have the same
`imageMultiset` if and only if there exists a bijection intertwining them. -/
theorem exists_equiv_of_imageMultiset_eq {I J α : Type*} [Fintype I] [Fintype J]
    (f : I → α) (g : J → α) :
    imageMultiset f = imageMultiset g ↔ ∃ e : I ≃ J, ∀ i, g (e i) = f i := by
  constructor
  · intro h
    classical
    have hcard (a : α) :
        Fintype.card {i : I // f i = a} = Fintype.card {j : J // g j = a} := by
      rw [card_fiber_eq_imageMultiset_count f a, card_fiber_eq_imageMultiset_count g a, h]
    refine ⟨Equiv.ofFiberEquiv (f := f) (g := g)
      (fun a => Fintype.equivOfCardEq (hcard a)), fun i => ?_⟩
    exact Equiv.ofFiberEquiv_map (f := f) (g := g)
      (fun a => Fintype.equivOfCardEq (hcard a)) i
  · rintro ⟨e, he⟩
    have hcomp : g ∘ e = f := funext he
    rw [← hcomp, imageMultiset_comp_equiv]

/-- Universal factorization: an observable on finite configurations is permutation-invariant
if and only if it depends solely on `imageMultiset`. -/
theorem factors_through_imageMultiset_iff {I α β : Type*} [Fintype I]
    (F : (I → α) → β) :
    (∀ (σ : Equiv.Perm I) (f : I → α), F (f ∘ σ) = F f) ↔
      ∀ f₁ f₂ : I → α, imageMultiset f₁ = imageMultiset f₂ → F f₁ = F f₂ := by
  constructor
  · intro hinv f₁ f₂ heq
    obtain ⟨σ, hσ⟩ := (exists_equiv_of_imageMultiset_eq f₁ f₂).mp heq
    have hcomp : f₂ ∘ σ = f₁ := funext hσ
    rw [← hcomp, hinv σ f₂]
  · intro hfac σ f
    exact hfac (f ∘ σ) f (imageMultiset_comp_equiv σ f)

/-- Exact-label eligibility: stock unit `u` is eligible for demand `d` when their labels match. -/
def fiberEligible {D U α : Type*} [Fintype U] [DecidableEq α]
    (claim : D → α) (stock : U → α) (d : D) : Finset U :=
  Finset.univ.filter fun u => stock u = claim d

/-- Exact-label matching is feasible iff the demand label multiset is contained in the stock
label multiset. -/
theorem hallFeasible_fiberEligible_iff {D U α : Type*}
    [Fintype D] [Fintype U] [DecidableEq α]
    (claim : D → α) (stock : U → α) :
    HallFeasible (fiberEligible claim stock) ↔ imageMultiset claim ≤ imageMultiset stock := by
  classical
  constructor
  · rintro ⟨alloc, inj, allowed⟩
    apply Multiset.le_iff_count.2
    intro a
    rw [imageMultiset_count, imageMultiset_count]
    apply Finset.card_le_card_of_injOn alloc _ inj.injOn
    intro d hd
    exact Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,
       (Finset.mem_filter.mp (allowed d)).2.trans (Finset.mem_filter.mp hd).2⟩
  · intro supply
    apply (hallFeasible_iff_hall _).2
    intro s
    have fiber (a : α) :
        (s.filter fun d => claim d = a).card ≤ (Finset.univ.filter fun u => stock u = a).card := by
      have h := Multiset.le_iff_count.1 supply a
      rw [imageMultiset_count, imageMultiset_count] at h
      exact (Finset.card_le_card (Finset.filter_subset_filter _ (Finset.subset_univ s))).trans h
    have neighborhood :
        (Finset.univ.filter fun u => stock u ∈ s.image claim) =
          s.biUnion (fiberEligible claim stock) := by
      ext u
      simp [fiberEligible, eq_comm (a := stock u)]
    calc
      s.card = ∑ a ∈ s.image claim, (s.filter fun d => claim d = a).card :=
        Finset.card_eq_sum_card_image claim s
      _ ≤ ∑ a ∈ s.image claim, (Finset.univ.filter fun u => stock u = a).card :=
        Finset.sum_le_sum fun a _ => fiber a
      _ = (s.biUnion (fiberEligible claim stock)).card :=
        (Finset.sum_card_fiberwise_eq_card_filter Finset.univ (s.image claim) stock).trans
          (congrArg Finset.card neighborhood)

/-- Exact-label matching is exhaustive iff the demand and stock label multisets coincide. -/
theorem hallExhaustive_fiberEligible_iff {D U α : Type*}
    [Fintype D] [Fintype U] [DecidableEq α]
    (claim : D → α) (stock : U → α) :
    HallExhaustive (fiberEligible claim stock) ↔ imageMultiset claim = imageMultiset stock := by
  rw [exists_equiv_of_imageMultiset_eq]
  constructor
  · rintro ⟨f, hbij, hmem⟩
    exact ⟨Equiv.ofBijective f hbij, fun d => (Finset.mem_filter.mp (hmem d)).2⟩
  · rintro ⟨e, he⟩
    exact ⟨e, e.bijective, fun d => Finset.mem_filter.mpr ⟨Finset.mem_univ _, he d⟩⟩

/-! ### Sorted enumeration and co-monotonic matching -/

/-- Enumerate a finite type `I` of cardinality `m` in nondecreasing order of `f : I → α`. -/
noncomputable def sortedEnumeration {I α : Type*} [Fintype I] [LinearOrder α]
    (f : I → α) {m : ℕ} (h : Fintype.card I = m) : Fin m ≃ I :=
  let u := (Fintype.equivFinOfCardEq h).symm
  (Tuple.sort (f ∘ u)).trans u

/-- Composing `f` with `sortedEnumeration f h` is monotone. -/
theorem monotone_comp_sortedEnumeration {I α : Type*} [Fintype I] [LinearOrder α]
    (f : I → α) {m : ℕ} (h : Fintype.card I = m) :
    Monotone (f ∘ sortedEnumeration f h) :=
  Tuple.monotone_sort (f ∘ (Fintype.equivFinOfCardEq h).symm)

theorem exists_sorted_enumeration {I α : Type*} [Fintype I] [LinearOrder α]
    (f : I → α) {m : ℕ} (h : Fintype.card I = m) :
    ∃ e : Fin m ≃ I, Monotone (f ∘ e) :=
  ⟨sortedEnumeration f h, monotone_comp_sortedEnumeration f h⟩

/-- Any two equal-cardinality finite index types labeled in a linear order have a
co-monotonic (`Monovary`) bijection. -/
theorem exists_monovary_equiv {I J α : Type*} [Fintype I] [Fintype J] [LinearOrder α]
    (f : I → α) (g : J → α) (h : Fintype.card I = Fintype.card J) :
    ∃ e : I ≃ J, Monovary (g ∘ e) f := by
  let u := sortedEnumeration f h
  let v := sortedEnumeration g rfl
  refine ⟨u.symm.trans v, ?_⟩
  have hu : Monotone (f ∘ u) := monotone_comp_sortedEnumeration f h
  have hv : Monotone (g ∘ v) := monotone_comp_sortedEnumeration g rfl
  simpa [Function.comp_def] using (hv.monovary hu).comp_right u.symm

end FiberMultisetAndSorting

/-! ### 1D cut-distance telescoping over linearly ordered additive commutative groups -/

section CutTelescoping

/-- Left-cut indicator assigning weight `w` to indices at or to the left of cut `k`, and `0`
strictly to the right. -/
def leftCutIndicator {G : Type*} [Zero G] (w : G) (k i : ℕ) : G :=
  if i ≤ k then w else 0

/-- Unit left-cut indicator taking value `1` at or to the left of cut `k` and `0` to the right. -/
def unitLeftCut {G : Type*} [Zero G] [One G] (k i : ℕ) : G :=
  leftCutIndicator (1 : G) k i

/-- For nonnegative weight `w`, `leftCutIndicator w k` is antitone in the position index. -/
theorem leftCutIndicator_antitone {G : Type*} [Zero G] [Preorder G]
    {w : G} (hw : 0 ≤ w) (k : ℕ) {a b : ℕ} (hab : a ≤ b) :
    leftCutIndicator w k b ≤ leftCutIndicator w k a := by
  unfold leftCutIndicator
  by_cases hb : b ≤ k
  · simp [ite_eq_left hb, ite_eq_left (hab.trans hb)]
  · by_cases ha : a ≤ k
    · simp [ite_eq_right hb, ite_eq_left ha, hw]
    · simp [ite_eq_right hb, ite_eq_right ha]

/-- Summing consecutive threshold gaps weighted by `leftCutIndicator` across all `n - 1`
interior cuts telescopes to `t (n - 1) - t i.val`. -/
theorem sum_leftCutIndicator_weighted {G : Type*} [AddCommGroup G]
    {n : ℕ} (t : ℕ → G) (i : Fin n) :
    ∑ k ∈ Finset.range (n - 1), leftCutIndicator (t (k + 1) - t k) k i.val =
      t (n - 1) - t i.val := by
  have hfilter : (Finset.range (n - 1)).filter (fun k => i.val ≤ k) =
      Finset.Ico i.val (n - 1) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico]
    exact and_comm
  calc
    ∑ k ∈ Finset.range (n - 1), leftCutIndicator (t (k + 1) - t k) k i.val
        = ∑ k ∈ (Finset.range (n - 1)).filter (fun k => i.val ≤ k), (t (k + 1) - t k) :=
          (Finset.sum_filter (s := Finset.range (n - 1))
            (fun k => i.val ≤ k) (fun k => t (k + 1) - t k)).symm
    _ = ∑ k ∈ Finset.Ico i.val (n - 1), (t (k + 1) - t k) := by rw [hfilter]
    _ = t (n - 1) - t i.val := Finset.sum_Ico_sub t (by have := i.isLt; omega)

/-- Signed 1D cut-telescoping identity over any additive commutative group: `t j - t i` equals
the sum of signed cut-indicator differences across all interior cuts. -/
theorem cut_telescoping_sub {G : Type*} [AddCommGroup G]
    {n : ℕ} (t : ℕ → G) (i j : Fin n) :
    t j.val - t i.val =
      ∑ k ∈ Finset.range (n - 1),
        (leftCutIndicator (t (k + 1) - t k) k i.val -
         leftCutIndicator (t (k + 1) - t k) k j.val) := by
  rw [Finset.sum_sub_distrib, sum_leftCutIndicator_weighted, sum_leftCutIndicator_weighted]
  abel

/-- Unsigned 1D cut-distance telescoping across monotone thresholds over any linearly ordered
additive commutative group (covering both `ℤ` and `ℝ`): `|t i - t j|` equals the sum of
absolute cut-indicator differences weighted by consecutive threshold gaps. -/
theorem cut_telescoping_distance {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {t : ℕ → G} (ht : Monotone t) (i j : Fin n) :
    |t i.val - t j.val| =
      ∑ k ∈ Finset.range (n - 1),
        |leftCutIndicator (t (k + 1) - t k) k i.val -
         leftCutIndicator (t (k + 1) - t k) k j.val| := by
  have ordered (a b : Fin n) (hab : a.val ≤ b.val) :
      |t a.val - t b.val| =
        ∑ k ∈ Finset.range (n - 1),
          |leftCutIndicator (t (k + 1) - t k) k a.val -
           leftCutIndicator (t (k + 1) - t k) k b.val| := by
    have hnonneg (k : ℕ) :
        0 ≤ leftCutIndicator (t (k + 1) - t k) k a.val -
            leftCutIndicator (t (k + 1) - t k) k b.val :=
      sub_nonneg.mpr
        (leftCutIndicator_antitone (sub_nonneg.mpr (ht (Nat.le_succ k))) k hab)
    simp_rw [abs_of_nonneg (hnonneg _)]
    rw [← cut_telescoping_sub t a b, abs_of_nonpos (sub_nonpos.mpr (ht hab))]
    abel
  rcases le_total i.val j.val with h | h
  · exact ordered i j h
  · rw [abs_sub_comm (t i.val) (t j.val), ordered j i h]
    exact Finset.sum_congr rfl fun _ _ => abs_sub_comm _ _

/-- Cut-distance telescoping for a monotone sequence of `n` thresholds indexed by `Fin n`. -/
theorem cut_telescoping_fin_distance {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {t : Fin n → G} (ht : Monotone t) (i j : Fin n) :
    |t i - t j| =
      ∑ k : Fin (n - 1),
        |leftCutIndicator (t ⟨k.val + 1, by have := k.isLt; omega⟩ -
            t ⟨k.val, by have := k.isLt; omega⟩) k.val i.val -
         leftCutIndicator (t ⟨k.val + 1, by have := k.isLt; omega⟩ -
            t ⟨k.val, by have := k.isLt; omega⟩) k.val j.val| := by
  have hn : 0 < n := by have := i.isLt; omega
  let tExt : ℕ → G := fun m => if h : m < n then t ⟨m, h⟩ else t ⟨n - 1, by omega⟩
  have htExt : Monotone tExt := by
    intro a b hab
    dsimp only [tExt]
    by_cases hb : b < n
    · have ha : a < n := lt_of_le_of_lt hab hb
      rw [dite_eq_left ha, dite_eq_left hb]
      exact ht (Fin.le_def.mpr hab)
    · by_cases ha : a < n
      · rw [dite_eq_left ha, dite_eq_right hb]
        exact ht (show (⟨a, ha⟩ : Fin n) ≤ ⟨n - 1, by omega⟩ from show a ≤ n - 1 by omega)
      · simp [dite_eq_right ha, dite_eq_right hb]
  have hExt_eq (x : Fin n) : tExt x.val = t x := by
    dsimp only [tExt]
    rw [dite_eq_left x.isLt]
  have hmain := cut_telescoping_distance htExt i j
  rw [hExt_eq i, hExt_eq j] at hmain
  rw [hmain, Finset.sum_range
    (fun k =>
      |leftCutIndicator (tExt (k + 1) - tExt k) k i.val -
       leftCutIndicator (tExt (k + 1) - tExt k) k j.val|)]
  refine Finset.sum_congr rfl fun k _ => ?_
  have hk : k.val < n - 1 := k.isLt
  have hk1 : k.val + 1 < n := by omega
  have hk0 : k.val < n := by omega
  simp only [tExt, dite_eq_left hk1, dite_eq_left hk0]

/-- Uniform-step 1D cut-distance telescoping for multiples `k • u` of a nonnegative step `u`. -/
theorem cut_telescoping_nsmul {G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {n : ℕ} {u : G} (hu : 0 ≤ u) (i j : Fin n) :
    |i.val • u - j.val • u| =
      ∑ k ∈ Finset.range (n - 1),
        |leftCutIndicator u k i.val - leftCutIndicator u k j.val| := by
  have hstep (k : ℕ) : (k + 1) • u - k • u = u := by
    rw [succ_nsmul, add_sub_cancel_left]
  simpa only [hstep] using
    cut_telescoping_distance (t := fun k : ℕ => k • u) (nsmul_left_monotone hu) i j

/-- Sum of unit left-cut indicators across `Finset.range (n - 1)` over any additive
commutative group with `1` (covering both `ℤ` and `ℝ`). -/
theorem sum_unitLeftCut {G : Type*} [AddCommGroupWithOne G] {n : ℕ} (i : Fin n) :
    ∑ k ∈ Finset.range (n - 1), unitLeftCut (G := G) k i.val =
      ((n - 1 : ℕ) : G) - (i.val : G) := by
  have hstep (k : ℕ) : ((k + 1 : ℕ) : G) - (k : G) = 1 := by
    rw [Nat.cast_add, Nat.cast_one, add_sub_cancel_left]
  have h := sum_leftCutIndicator_weighted (t := fun k : ℕ => (k : G)) i
  simpa only [hstep, unitLeftCut] using h

/-- Unit-step 1D cut-distance telescoping over any linearly ordered additive commutative group
with `0 ≤ 1` (covering both `ℤ` and `ℝ`). -/
theorem cut_telescoping_natCast {G : Type*} [AddCommGroupWithOne G] [LinearOrder G]
    [IsOrderedAddMonoid G] (h1 : (0 : G) ≤ 1) {n : ℕ} (i j : Fin n) :
    |(i.val : G) - (j.val : G)| =
      ∑ k ∈ Finset.range (n - 1),
        |unitLeftCut (G := G) k i.val - unitLeftCut (G := G) k j.val| := by
  simpa only [nsmul_one, unitLeftCut] using cut_telescoping_nsmul (G := G) h1 i j

/-- Triangle-inequality tightness for a finset sum of uniformly nonnegative terms. -/
theorem abs_sum_eq_sum_abs_of_nonneg {ι G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {s : Finset ι} {f : ι → G} (h : ∀ i ∈ s, 0 ≤ f i) :
    |∑ i ∈ s, f i| = ∑ i ∈ s, |f i| := by
  rw [abs_of_nonneg (Finset.sum_nonneg h)]
  exact (Finset.sum_congr rfl fun i hi => abs_of_nonneg (h i hi)).symm

/-- Triangle-inequality tightness for a finset sum of uniformly nonpositive terms. -/
theorem abs_sum_eq_sum_abs_of_nonpos {ι G : Type*} [AddCommGroup G] [LinearOrder G]
    [IsOrderedAddMonoid G] {s : Finset ι} {f : ι → G} (h : ∀ i ∈ s, f i ≤ 0) :
    |∑ i ∈ s, f i| = ∑ i ∈ s, |f i| := by
  rw [abs_of_nonpos (Finset.sum_nonpos h), ← Finset.sum_neg_distrib]
  exact (Finset.sum_congr rfl fun i hi => abs_of_nonpos (h i hi)).symm

end CutTelescoping

open ModalAndOntology in
theorem qualitativeView_eq_iff_imageMultiset {I O : Type*} [Fintype I] (f g : I → O) :
    qualitativeView f = qualitativeView g ↔ imageMultiset f = imageMultiset g := by
  rw [qualitativeView_eq_iff, exists_equiv_of_imageMultiset_eq]
  constructor
  · rintro ⟨⟨e, he⟩⟩
    exact ⟨e, he⟩
  · rintro ⟨e, he⟩
    exact ⟨⟨e, he⟩⟩

end DDF.Foundations.NonFungibleMatchingAndPhase
