import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Order.RelIso.Basic
import Mathlib.Tactic

/-!
# Repeated anchors and their vertex signatures

A signature records equality and both directed comparisons with every named
anchor vertex. If the signatures have matching populations and determine every
ordered comparison, a fiberwise bijection is an isomorphism taking each
named anchor vertex to its counterpart. No uniqueness of the anchor is needed.
-/

namespace DeckLocal.Overlaps

open Finset

abbrev Tag (I : Type*) := I → Bool × Bool × Bool

def signature {I A : Type*} [DecidableEq A] (r : A → A → Prop) [DecidableRel r]
    (a : I → A) (x : A) : Tag I :=
  fun i => (decide (a i = x), decide (r (a i) x), decide (r x (a i)))

def IsCopy {I A : Type*} (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r]
    (a : I → A) : Prop :=
  Function.Injective a ∧ ∀ i j, decide (r (a i) (a j)) = H i j

noncomputable def copies {I A : Type*} [Fintype I] [Fintype A]
    (H : I → I → Bool) (r : A → A → Prop) [DecidableRel r] : Finset (I → A) := by
  classical exact univ.filter (IsCopy H r)

@[simp] theorem mem_copies {I A : Type*} [Fintype I] [Fintype A]
    {H : I → I → Bool} {r : A → A → Prop} [DecidableRel r] {a : I → A} :
    a ∈ copies H r ↔ IsCopy H r a := by
  classical simp [copies]

noncomputable def population {I A : Type*} [DecidableEq A] [Fintype A]
    (r : A → A → Prop) [DecidableRel r] (a : I → A) (t : Tag I) : ℕ := by
  classical exact (univ.filter fun x => signature r a x = t).card

/-- The same rule must work for every named copy in the source. -/
def Coherent {I A : Type*} [DecidableEq A] (H : I → I → Bool)
    (r : A → A → Prop) [DecidableRel r] (rule : Tag I → Tag I → Bool) : Prop :=
  ∀ a, IsCopy H r a → ∀ x y, decide (r x y) = rule (signature r a x) (signature r a y)

theorem iso_of_signatures {I A B : Type*} [DecidableEq A] [DecidableEq B]
    [Fintype A] [Fintype B] {r : A → A → Prop} {s : B → B → Prop}
    [DecidableRel r] [DecidableRel s] (a : I → A) (b : I → B)
    (rule : Tag I → Tag I → Bool)
    (hist : ∀ t, population r a t = population s b t)
    (hr : ∀ x y, decide (r x y) = rule (signature r a x) (signature r a y))
    (hs : ∀ x y, decide (s x y) = rule (signature s b x) (signature s b y)) :
    ∃ e : r ≃r s, ∀ i, e (a i) = b i := by
  classical
  have card (t : Tag I) : Fintype.card {x // signature r a x = t} =
      Fintype.card {y // signature s b y = t} := by
    simpa only [Fintype.card_subtype, population] using hist t
  let pieces (t : Tag I) := Fintype.equivOfCardEq (card t)
  let e := Equiv.ofFiberEquiv pieces
  have sig (x : A) : signature s b (e x) = signature r a x :=
    Equiv.ofFiberEquiv_map pieces x
  let iso : r ≃r s := {
    toEquiv := e
    map_rel_iff' := by
      intro x y
      apply decide_eq_decide.mp
      rw [hs, sig, sig, hr]
  }
  refine ⟨iso, fun i => ?_⟩
  have he := congrArg Prod.fst (congrFun (sig (a i)) i)
  change decide (b i = e (a i)) = decide (a i = a i) at he
  exact (of_decide_eq_true (he.trans (decide_eq_true rfl))).symm

/-- Exact first and second moments detect a constant finite population. -/
theorem constant_of_moments {A : Type*} (S : Finset A) (v : A → ℕ) (m : ℕ)
    (linear : ∑ x ∈ S, v x = S.card * m)
    (quadratic : ∑ x ∈ S, v x * v x = S.card * (m*m)) :
    ∀ x ∈ S, v x = m := by
  have lin : (∑ x ∈ S, (v x : ℤ)) = (S.card : ℤ) * m := by exact_mod_cast linear
  have quad : (∑ x ∈ S, (v x : ℤ) * v x) = (S.card : ℤ) * (m*m) := by
    exact_mod_cast quadratic
  have zero : ∑ x ∈ S, ((v x : ℤ) - m)^2 = 0 := by
    calc
      _ = ∑ x ∈ S, ((v x : ℤ)*v x - (2*(m:ℤ))*v x + (m:ℤ)*m) :=
        sum_congr rfl (fun x _ => by ring)
      _ = 0 := by rw [sum_add_distrib, sum_sub_distrib, ← mul_sum, lin, quad]; simp; ring
  intro x hx
  have h := (sum_sq_eq_zero_iff S (fun x => (v x : ℤ) - m)).mp zero x hx
  exact_mod_cast sub_eq_zero.mp h

private theorem two_values {a b c d : ℤ} (total : a+b=c+d)
    (squares : a*a+b*b=c*c+d*d) : c = a ∨ d = a := by
  have product : c*d = a*b := by
    have h := congrArg (fun z : ℤ => z*z) total
    nlinarith
  have fact : (c-a)*(d-a)=0 := by
    have h := congrArg (fun z : ℤ => a*z) total
    nlinarith
  simpa only [mul_eq_zero, sub_eq_zero] using fact

private theorem align {I : Type*} {a b c d : I → ℤ} (i : I) (hne : a i ≠ b i)
    (base : c i = a i) (sum : ∀ j, a j + b j = c j + d j)
    (mixed : ∀ j, a i * a j + b i * b j = c i * c j + d i * d j) : a = c := by
  have other : d i = b i := by linarith [sum i]
  funext j
  have m := mixed j
  rw [base, other] at m
  have s := congrArg (fun z : ℤ => b i*z) (sum j)
  have fact : (a i - b i)*(a j - c j) = 0 := by nlinarith
  exact sub_eq_zero.mp ((mul_eq_zero.mp fact).resolve_left (sub_ne_zero.mpr hne))

/-- First and mixed second moments determine an unordered pair of entire
vectors. Choosing the sign in one nonconstant coordinate aligns all others. -/
theorem two_populations {I : Type*} {a b c d : I → ℕ}
    (sum : ∀ i, a i + b i = c i + d i)
    (mixed : ∀ i j, a i*a j + b i*b j = c i*c j + d i*d j) : a = c ∨ a = d := by
  classical
  let A (i : I) : ℤ := a i
  let B (i : I) : ℤ := b i
  let C (i : I) : ℤ := c i
  let D (i : I) : ℤ := d i
  have sums (i : I) : A i + B i = C i + D i := by dsimp [A,B,C,D]; exact_mod_cast sum i
  have moments (i j : I) : A i*A j+B i*B j=C i*C j+D i*D j := by
    dsimp [A,B,C,D]; exact_mod_cast mixed i j
  have eqn {f g : I → ℕ} (h : (fun i => (f i : ℤ)) = fun i => (g i : ℤ)) : f = g := by
    funext i
    exact_mod_cast congrFun h i
  by_cases same : ∀ i, A i = B i
  · left
    apply eqn
    funext i
    change A i = C i
    rcases two_values (sums i) (moments i i) with h | h
    · exact h.symm
    · linarith [sums i, same i]
  · obtain ⟨i, hi⟩ := not_forall.mp same
    rcases two_values (sums i) (moments i i) with h | h
    · exact Or.inl (eqn (align i hi h sums (moments i)))
    · apply Or.inr
      apply eqn
      exact align i hi h (fun j => (sums j).trans (add_comm _ _))
        (fun j => (moments i j).trans (add_comm _ _))

end DeckLocal.Overlaps

#print axioms DeckLocal.Overlaps.iso_of_signatures
#print axioms DeckLocal.Overlaps.constant_of_moments
#print axioms DeckLocal.Overlaps.two_populations
