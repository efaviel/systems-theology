import DeckLocal.Overlaps
import DeckLocal.CardCount

/-!
# Rooted statistics from one ordinary directed deck

All named copies contribute, including copies which intersect each other.
The extra points are free to repeat. The first and mixed second moments
therefore use exactly one and two further index positions.
-/

namespace DeckLocal.Overlaps

open Finset
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private abbrev View (J : Type*) := (J → J → Bool) × (J → J → Bool)

private def diagram {J A : Type*} [DecidableEq A] (r : A → A → Prop)
    [DecidableRel r] (g : J → A) : View J :=
  (fun i j => decide (g i = g j), fun i j => decide (r (g i) (g j)))

private def rooted {I J : Type*} (H : I → I → Bool) (m : I → J) (v : View J) : Prop :=
  (∀ i j, v.1 (m i) (m j) = true ↔ i = j) ∧ ∀ i j, v.2 (m i) (m j) = H i j

private def tagAt {I J : Type*} (m : I → J) (z : J) (v : View J) : Tag I :=
  fun i => (v.1 (m i) z, v.2 (m i) z, v.2 z (m i))

private theorem rooted_read {I J A : Type*} [DecidableEq A] (H : I → I → Bool)
    (m : I → J) (r : A → A → Prop) [DecidableRel r] (g : J → A) :
    rooted H m (diagram r g) ↔ IsCopy H r (fun i => g (m i)) := by
  simp only [rooted, diagram, decide_eq_true_eq, IsCopy]
  constructor
  · rintro ⟨h, e⟩
    exact ⟨fun {i j} p => (h i j).mp p, e⟩
  · rintro ⟨h, e⟩
    exact ⟨fun i j => ⟨fun eq => h eq,fun p => congrArg (fun z => g (m z)) p⟩,e⟩

private def appendPoint {I A : Type*} (a : I → A) (x : A) : I ⊕ Unit → A :=
  Sum.elim a (fun _ => x)

private def appendEquiv (I A : Type*) : ((I ⊕ Unit) → A) ≃ (I → A) × A where
  toFun g := (fun i => g (.inl i), g (.inr ()))
  invFun p := appendPoint p.1 p.2
  left_inv g := by funext z; rcases z with z | ⟨⟩ <;> rfl
  right_inv p := rfl

private theorem sum_append {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (F : (I ⊕ Unit → A) → ℕ) :
    (∑ g, F g) = ∑ a : I → A, ∑ x : A, F (appendPoint a x) := by
  classical
  let e := appendEquiv I A
  calc
    _ = ∑ p : (I → A) × A, F (e.symm p) :=
      Fintype.sum_equiv e _ _ (fun g => by rw [Equiv.symm_apply_apply])
    _ = _ := Fintype.sum_prod_type _

private theorem sum_append₂ {I A : Type*} [Fintype I] [DecidableEq I] [Fintype A]
    (F : ((I ⊕ Unit) ⊕ Unit → A) → ℕ) :
    (∑ g, F g) = ∑ a : I → A, ∑ x : A, ∑ y : A, F (appendPoint (appendPoint a x) y) := by
  classical
  exact (sum_append F).trans (sum_append _)

variable {I : Type} [Fintype I] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s]

private theorem diagram_eq {J : Type} [Fintype J] [DecidableEq J]
    (h : SameDeck r s k) (hkn : k ≤ n) (W : View J → ℕ) (size : Fintype.card J ≤ k) :
    (∑ f : J → Fin n, W (diagram r f)) = ∑ f : J → Fin n, W (diagram s f) := by
  have raw := DeckLocal.allMapWeight_eq h hkn (fun a b => W (a,b)) size
  refine Eq.trans ?_ (raw.trans ?_)
  all_goals
    apply sum_congr ?_ (fun _ _ => rfl)
    ext x
    simp only [mem_univ]

/-- Multiplicity of the named anchor alone. -/
theorem copy_count_eq (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (budget : Fintype.card I ≤ k) : (copies H r).card = (copies H s).card := by
  classical
  let W (v : View I) : ℕ := if rooted H id v then 1 else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ g : I → Fin n, W (diagram q g)) = (copies H q).card := by
    simp only [W, rooted_read, id_eq, sum_boole, Nat.cast_id, copies]
  exact (one r).symm.trans ((diagram_eq h hkn W budget).trans
    (one s))

/-- All one-point rooted weights, including adjacency to each named vertex. -/
theorem one_point_eq (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (W : Tag I → ℕ) (budget : Fintype.card I + 1 ≤ k) :
    (∑ a ∈ copies H r, ∑ x, W (signature r a x)) =
    ∑ b ∈ copies H s, ∑ y, W (signature s b y) := by
  classical
  let V (v : View (I ⊕ Unit)) : ℕ :=
    if rooted H Sum.inl v then W (tagAt Sum.inl (.inr ()) v) else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ g, V (diagram q g)) = ∑ a ∈ copies H q, ∑ x, W (signature q a x) := by
    rw [sum_append, copies, sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases valid : IsCopy H q a
    · simp only [V, rooted_read, appendPoint, Sum.elim_inl, valid, ite_true]
      rfl
    · simp only [V, rooted_read, appendPoint, Sum.elim_inl, valid, ite_false, sum_const_zero]
  have size : Fintype.card (I ⊕ Unit) ≤ k := by simpa using budget
  exact (one r).symm.trans ((diagram_eq h hkn V size).trans
    (one s))

/-- All two-point rooted weights, including the relation between the extras. -/
theorem two_point_eq (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (W : Tag I → Tag I → Bool → ℕ) (budget : Fintype.card I + 2 ≤ k) :
    (∑ a ∈ copies H r, ∑ x, ∑ y, W (signature r a x) (signature r a y) (decide (r x y))) =
    ∑ b ∈ copies H s, ∑ x, ∑ y, W (signature s b x) (signature s b y) (decide (s x y)) := by
  classical
  let old (i : I) : (I ⊕ Unit) ⊕ Unit := .inl (.inl i)
  let p : (I ⊕ Unit) ⊕ Unit := .inl (.inr ())
  let z : (I ⊕ Unit) ⊕ Unit := .inr ()
  let V (v : View ((I ⊕ Unit) ⊕ Unit)) : ℕ := if rooted H old v then
    W (tagAt old p v) (tagAt old z v) (v.2 p z) else 0
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ g, V (diagram q g)) =
      ∑ a ∈ copies H q, ∑ x, ∑ y, W (signature q a x) (signature q a y) (decide (q x y)) := by
    rw [sum_append₂, copies, sum_filter]
    apply sum_congr rfl
    intro a _
    by_cases valid : IsCopy H q a
    · simp only [V, old, rooted_read, appendPoint, Sum.elim_inl, valid, ite_true]
      rfl
    · simp only [V, old, rooted_read, appendPoint, Sum.elim_inl, valid, ite_false, sum_const_zero]
  have size : Fintype.card ((I ⊕ Unit) ⊕ Unit) ≤ k := by simpa [Nat.add_assoc] using budget
  exact (one r).symm.trans ((diagram_eq h hkn V size).trans
    (one s))

private theorem population_sum {A : Type*} [Fintype A] [DecidableEq A]
    (q : A → A → Prop) [DecidableRel q] (a : I → A) (t : Tag I) :
    population q a t = ∑ x, if signature q a x = t then 1 else 0 := by
  classical
  simp only [population, sum_boole, Nat.cast_id]
  congr 1
  ext x
  simp only [mem_filter, mem_univ, true_and]

theorem first_moment (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (budget : Fintype.card I + 1 ≤ k) (t : Tag I) :
    ∑ a ∈ copies H r, population r a t = ∑ b ∈ copies H s, population s b t := by
  classical
  simpa only [← population_sum] using
    one_point_eq h hkn H (fun q => if q = t then 1 else 0) budget

theorem mixed_moment (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (budget : Fintype.card I + 2 ≤ k) (t u : Tag I) :
    (∑ a ∈ copies H r, population r a t * population r a u) =
      ∑ b ∈ copies H s, population s b t * population s b u := by
  classical
  let W (v w : Tag I) (_ : Bool) : ℕ :=
    (if v = t then 1 else 0) * (if w = u then 1 else 0)
  have one (q : Fin n → Fin n → Prop) [DecidableRel q] (a : I → Fin n) :
      (∑ x, ∑ y, W (signature q a x) (signature q a y) (decide (q x y))) =
      population q a t * population q a u := by
    simp only [W, population_sum, Fintype.sum_mul_sum]
  simpa only [one] using two_point_eq h hkn H W budget

theorem coherent_transfer (h : SameDeck r s k) (hkn : k ≤ n) (H : I → I → Bool)
    (budget : Fintype.card I + 2 ≤ k) (rule : Tag I → Tag I → Bool)
    (coherent : Coherent H r rule) : Coherent H s rule := by
  classical
  let W (v w : Tag I) (b : Bool) : ℕ := if b = rule v w then 0 else 1
  have hz : (∑ a ∈ copies H r, ∑ x, ∑ y,
      W (signature r a x) (signature r a y) (decide (r x y))) = 0 := by
    apply sum_eq_zero
    intro a ha
    simp only [W, coherent a (mem_copies.mp ha), ite_true, sum_const_zero]
  have target := (two_point_eq h hkn H W budget).symm.trans hz
  intro b hb x y
  have zero (S : Finset (Fin n)) (v : Fin n → ℕ) (hs : ∑ z ∈ S, v z = 0)
      (z : Fin n) (hz : z ∈ S) : v z = 0 :=
    (sum_eq_zero_iff_of_nonneg (fun i _ => Nat.zero_le (v i))).mp hs z hz
  have b0 := (sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)).mp target b (mem_copies.mpr hb)
  have x0 := zero _ _ b0 x (mem_univ x)
  have y0 := zero _ _ x0 y (mem_univ y)
  by_contra bad
  simp [W, bad] at y0

end DeckLocal.Overlaps

#print axioms DeckLocal.Overlaps.one_point_eq
#print axioms DeckLocal.Overlaps.two_point_eq
#print axioms DeckLocal.Overlaps.mixed_moment
#print axioms DeckLocal.Overlaps.coherent_transfer
