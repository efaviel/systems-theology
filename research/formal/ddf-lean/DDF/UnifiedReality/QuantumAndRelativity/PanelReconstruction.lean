import DDF.Reality.GroundingReconstruction
import DDF.UnifiedReality.QuantumAndRelativity.QuantumRecordAgreement
import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# Reconstructing joint measurements from small panels

The size of a measurement is the sum of the ranks of its effects.
For a d-dimensional measurement of size below d + 2^k - 1, the joint
effects on at most k binary readers determine the entire observed table.
Only the first candidate has a size constraint.

The proof follows a smallest set of readers on which the two tables
disagree. The discrepancy must be supported on both sides of every
split, so each fork consumes rank. Scalar weights recover a weighted version of
the common cause counts of DDF.Reality.GroundingIncidence.
-/

set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction

open Finset Matrix Module
open DDF.Physics.QuantumCore
open DDF.Reality.GroundingIncidence
open QuantumRecordAgreement
open scoped Classical ComplexOrder Matrix
noncomputable section

variable {S I V W : Type} [Fintype S]

private abbrev nullSpace (A : Operator S) := LinearMap.ker A.mulVecLin

private theorem dims (A : Operator S) :
    A.rank + finrank ℂ (nullSpace A) = Fintype.card S := by
  rw [Matrix.rank, nullSpace, LinearMap.finrank_range_add_finrank_ker, finrank_pi]

/-- A direction needed on both sides of a split must be paid for twice. -/
private theorem fork (A B F : Operator S)
    (hA : nullSpace A ≤ nullSpace F) (hB : nullSpace B ≤ nullSpace F) :
    (A+B).rank + F.rank ≤ A.rank + B.rank := by
  have hs := Submodule.finrank_mono (sup_le hA hB)
  have hi : nullSpace A ⊓ nullSpace B ≤ nullSpace (A+B) := by
    intro x hx
    have a : A *ᵥ x = 0 := hx.1
    have b : B *ᵥ x = 0 := hx.2
    rw [nullSpace, LinearMap.mem_ker, mulVecLin_apply, add_mulVec, a, b, add_zero]
  have ht := Submodule.finrank_mono hi
  have hr := Submodule.finrank_sup_add_finrank_inf_eq (nullSpace A) (nullSpace B)
  have := dims A
  have := dims B
  have := dims F
  have := dims (A+B)
  omega

private theorem rank_sum (M : V → Operator S) (s : Finset V) :
    (∑ i ∈ s, M i).rank ≤ ∑ i ∈ s, (M i).rank := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert i s hi ih =>
    have a : nullSpace (0 : Operator S) = ⊤ := by simp [nullSpace]
    have h := fork (M i) (∑ j ∈ s, M j) 0 (by rw [a]; exact le_top)
      (by rw [a]; exact le_top)
    rw [rank_zero, add_zero] at h
    rw [sum_insert hi, sum_insert hi]
    exact h.trans (Nat.add_le_add_left ih _)

private theorem rank_pos {A : Operator S} (h : A ≠ 0) : 0 < A.rank := by
  by_contra! hh
  have z := LinearMap.range_eq_bot.mp
    (Submodule.finrank_eq_zero.mp (show A.rank = 0 by omega))
  apply h
  apply Matrix.mulVec_injective
  funext x
  change A.mulVecLin x = (0 : Operator S).mulVecLin x
  rw [z, mulVecLin_zero]

private theorem reverse_rank (F : Operator S) : (-F).rank = F.rank := by
  have h : nullSpace (-F) = nullSpace F := by
    ext x
    simp [nullSpace, LinearMap.mem_ker]
  have h' := dims (-F)
  rw [h] at h'
  exact Nat.add_right_cancel (h'.trans (dims F).symm)

/-- Matrix effect of the event that every reader in T answers yes.
The population s permits conditioning by earlier splits. -/
def joint (M : V → Operator S) (p : V → I → Prop) (s : Finset V) (T : Finset I) :=
  ∑ x ∈ s with ∀ e ∈ T, p x e, M x

omit [Fintype S] in
@[simp] theorem joint_empty (M : V → Operator S) (p : V → I → Prop) (s : Finset V) :
    joint M p s ∅ = ∑ v ∈ s, M v := by simp [joint]

private theorem support (M : V → Operator S) (p : V → I → Prop) (s : Finset V)
    (T : Finset I) (pos : ∀ x, (M x).PosSemidef) :
    nullSpace (∑ i ∈ s, M i) ≤ nullSpace (joint M p s T) := by
  intro x hx
  let P := fun v => ∀ e ∈ T, p v e
  let A := ∑ i ∈ s with P i, M i
  let B := ∑ i ∈ s with ¬P i, M i
  have a : A.PosSemidef := posSemidef_sum _ fun i _ => pos i
  have b : B.PosSemidef := posSemidef_sum _ fun i _ => pos i
  have z : (A+B) *ᵥ x = 0 := by
    rw [show A+B = ∑ i ∈ s, M i from sum_filter_add_sum_filter_not s P M]
    exact hx
  have eq : star x ⬝ᵥ A *ᵥ x + star x ⬝ᵥ B *ᵥ x = 0 := by
    rw [← dotProduct_add, ← add_mulVec, z, dotProduct_zero]
  exact a.dotProduct_mulVec_zero_iff.mp
    ((add_eq_zero_iff_of_nonneg (a.dotProduct_mulVec_nonneg x)
      (b.dotProduct_mulVec_nonneg x)).mp eq).1

private theorem fork_support (M : V → Operator S) (N : W → Operator S)
    (p : V → I → Prop) (q : W → I → Prop) (s : Finset V) (t : Finset W)
    (T : Finset I) (pm : ∀ x, (M x).PosSemidef) (pn : ∀ x, (N x).PosSemidef)
    (h : (∑ i ∈ s, M i) = ∑ j ∈ t, N j) :
    nullSpace (∑ i ∈ s, M i) ≤ nullSpace (joint M p s T - joint N q t T) := by
  intro x hx
  have l : joint M p s T *ᵥ x = 0 := support M p s T pm hx
  rw [h] at hx
  have r : joint N q t T *ᵥ x = 0 := support N q t T pn hx
  rw [nullSpace, LinearMap.mem_ker, mulVecLin_apply, sub_mulVec, l, r, sub_zero]

omit [Fintype S] in
private theorem split (M : V → Operator S) (p : V → I → Prop) (s : Finset V)
    (i : I) (T : Finset I) :
    joint M p (s.filter fun x => p x i) T = joint M p s (insert i T) ∧
    joint M p (s.filter fun x => p x i) T +
      joint M p (s.filter fun x => ¬p x i) T = joint M p s T := by
  constructor
  · simp [joint, filter_filter]
  · unfold joint
    rw [filter_comm, filter_comm (fun x => ¬p x i)]
    exact sum_filter_add_sum_filter_not _ _ _

/-- If a difference of rank r first appears on n+1 readers, even the
smaller candidate has at least (2^n - 1) r rows beyond its input rank. -/
theorem first_difference (M : V → Operator S) (N : W → Operator S)
    (p : V → I → Prop) (q : W → I → Prop)
    (pm : ∀ x, (M x).PosSemidef) (pn : ∀ x, (N x).PosSemidef)
    (s : Finset V) (t : Finset W) (T : Finset I) (n : ℕ) (size : T.card = n + 1)
    (h : ∀ U ⊆ T, U.card < T.card → joint M p s U = joint N q t U) :
    (∑ i ∈ s, M i).rank + 2^n * (joint M p s T - joint N q t T).rank ≤
      (∑ i ∈ s, (M i).rank) + (joint M p s T - joint N q t T).rank := by
  induction n generalizing T s t with
  | zero =>
    rw [pow_zero, one_mul]
    exact Nat.add_le_add_right (rank_sum M s) _
  | succ n ih =>
    obtain ⟨i,hi⟩ := card_pos.mp (show 0 < T.card by omega)
    obtain ⟨R,hiR,rfl⟩ : ∃ R : Finset I, i ∉ R ∧ T = insert i R :=
      ⟨T.erase i, notMem_erase _ _, (insert_erase hi).symm⟩
    rw [card_insert_of_notMem hiR] at size
    have nr : R.card = n+1 := by omega
    let a := fun x => p x i
    let b := fun x => q x i
    let s0 := s.filter a
    let t0 := t.filter b
    let s1 := s.filter fun x => ¬a x
    let t1 := t.filter fun x => ¬b x
    have same (U : Finset I) (hu : U ⊆ R) : joint M p s U = joint N q t U :=
      h U (hu.trans (subset_insert _ _))
        (lt_of_le_of_lt (card_le_card hu) (card_lt_card (ssubset_insert hiR)))
    have yes (U : Finset I) (hu : U ⊆ R) (lt : U.card < R.card) :
        joint M p s0 U = joint N q t0 U := by
      rw [(split M p s i U).1, (split N q t i U).1]
      apply h _ (insert_subset_insert i hu)
      rw [card_insert_of_notMem hiR]
      exact lt_of_le_of_lt (card_insert_le _ _) (Nat.succ_lt_succ lt)
    have no (U : Finset I) (hu : U ⊆ R) (lt : U.card < R.card) :
        joint M p s1 U = joint N q t1 U := by
      have ha := (split M p s i U).2
      rw [yes U hu lt, same U hu] at ha
      exact add_left_cancel (ha.trans (split N q t i U).2.symm)
    have hs0 : (∑ v ∈ s0, M v) = ∑ w ∈ t0, N w := by
      simpa only [joint_empty] using yes ∅ (empty_subset R) (by simp [nr])
    have hs1 : (∑ v ∈ s1, M v) = ∑ w ∈ t1, N w := by
      simpa only [joint_empty] using no ∅ (empty_subset R) (by simp [nr])
    let F := joint M p s (insert i R) - joint N q t (insert i R)
    have e0 : joint M p s0 R - joint N q t0 R = F := by
      rw [(split M p s i R).1, (split N q t i R).1]
    have e1 : joint M p s1 R - joint N q t1 R = -F := by
      have e : joint M p s0 R + joint M p s1 R =
          joint N q t0 R + joint N q t1 R :=
        (split M p s i R).2.trans ((same R (Subset.refl _)).trans (split N q t i R).2.symm)
      rw [← e0, neg_sub, sub_eq_sub_iff_add_eq_add]
      exact (add_comm _ _).trans e
    have lh := fork_support M N p q s0 t0 R pm pn hs0
    have rh := fork_support M N p q s1 t1 R pm pn hs1
    rw [e0] at lh
    rw [e1, show nullSpace (-F) = nullSpace F by
      ext x; simp [nullSpace, LinearMap.mem_ker]] at rh
    have forked := fork _ _ F lh rh
    have sum : (∑ v ∈ s0, M v) + (∑ v ∈ s1, M v) = ∑ v ∈ s, M v :=
      sum_filter_add_sum_filter_not s a M
    have cost : (∑ v ∈ s0, (M v).rank) + (∑ v ∈ s1, (M v).rank) =
        ∑ v ∈ s, (M v).rank :=
      sum_filter_add_sum_filter_not s a _
    rw [sum] at forked
    have l := ih s0 t0 R nr yes
    have r := ih s1 t1 R nr no
    rw [e0] at l
    rw [e1, reverse_rank] at r
    change _ + 2^(n+1) * F.rank ≤ _ + F.rank
    rw [pow_succ, Nat.mul_right_comm, Nat.mul_two]
    omega

/-- Low-order coincidence effects determine every intersection. The outcome
sets and reader functions on the two sides need not agree. -/
theorem recover_intersections (M : V → Operator S) (N : W → Operator S)
    (p : V → I → Prop) (q : W → I → Prop)
    (pm : ∀ x, (M x).PosSemidef) (pn : ∀ x, (N x).PosSemidef)
    (s : Finset V) (t : Finset W) (k : ℕ)
    (budget : (∑ i ∈ s, (M i).rank) + 1 < (∑ i ∈ s, M i).rank + 2^k)
    (agree : ∀ U : Finset I, U.card ≤ k → joint M p s U = joint N q t U) :
    ∀ T, joint M p s T = joint N q t T := by
  intro T
  by_contra ne
  let bad := T.powerset.filter fun U => joint M p s U ≠ joint N q t U
  have hb : T ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image bad Finset.card ⟨T,hb⟩
  obtain ⟨hut,hn⟩ := mem_filter.mp hu
  have big : k < U.card := lt_of_not_ge fun c => hn (agree U c)
  have r := rank_pos (sub_ne_zero.mpr hn)
  have hd := first_difference M N p q pm pn s t U (U.card-1) (by omega) (by
    intro B hB lt
    by_contra hne
    exact Nat.not_le.mpr lt (hmin B (mem_filter.mpr
      ⟨mem_powerset.mpr (hB.trans (mem_powerset.mp hut)),hne⟩)))
  have e : 2^k ≤ (2:ℕ)^(U.card-1) := Nat.pow_le_pow_right (by decide) (by omega)
  have hmul := Nat.mul_le_mul (show 2^k - 1 ≤ (2:ℕ)^(U.card-1) - 1 by omega) r
  simp only [Nat.sub_mul, Nat.mul_one, Nat.one_mul] at hmul
  have hbase := rank_sum M s
  omega

/-- The observable attached to one whole word. Hidden duplicates are added. -/
def word (M : V → Operator S) (p : V → I → Prop) (s : Finset V) (a : I → Prop) :=
  ∑ x ∈ s with p x = a, M x

omit [Fintype S] in
private theorem masks (M : V → Operator S) (N : W → Operator S)
    (p : V → I → Prop) (q : W → I → Prop) (s : Finset V) (t : Finset W)
    (h : ∀ T, joint M p s T = joint N q t T) (B : Finset I) :
    ∀ A, joint M p (s.filter fun x => ∀ e ∈ B, ¬p x e) A =
      joint N q (t.filter fun x => ∀ e ∈ B, ¬q x e) A := by
  induction B using Finset.induction_on with
  | empty => simpa using h
  | @insert e B _ ih =>
    intro A
    let u := s.filter fun x => ∀ i ∈ B, ¬p x i
    let v := t.filter fun x => ∀ i ∈ B, ¬q x i
    have a := (split M p u e A).2
    have b := (split N q v e A).2
    rw [(split M p u e A).1, ih, ih] at a
    rw [(split N q v e A).1] at b
    simpa [u, v, filter_filter, and_comm] using add_left_cancel (a.trans b.symm)

omit [Fintype S] in
private theorem isolate_word (M : V → Operator S) (p : V → I → Prop)
    (s : Finset V) (a : I → Prop) (T : Finset I)
    (h : ∀ x ∈ s, (∀ i ∈ T, p x i ↔ a i) → p x = a) :
    word M p s a =
      joint M p (s.filter fun x => ∀ e ∈ T.filter (fun i => ¬a i), ¬p x e)
        (T.filter a) := by
  rw [word, joint, filter_filter]
  apply sum_congr _ (fun _ _ => rfl)
  apply filter_congr
  intro x hxmem
  constructor
  · intro hx
    rw [hx]
    exact ⟨fun i hi => (mem_filter.mp hi).2, fun i hi => (mem_filter.mp hi).2⟩
  · rintro ⟨hn,hy⟩
    apply h x hxmem
    intro i hi
    exact ⟨fun hp => by_contra fun ha => hn i (mem_filter.mpr ⟨hi,ha⟩) hp,
      fun ha => hy i (mem_filter.mpr ⟨hi,ha⟩)⟩

omit [Fintype S] in
theorem recover_words (M : V → Operator S) (N : W → Operator S)
    (p : V → I → Prop) (q : W → I → Prop) (s : Finset V) (t : Finset W)
    (h : ∀ T, joint M p s T = joint N q t T) (a : I → Prop) :
    word M p s a = word N q t a := by
  obtain ⟨A, ha⟩ := isolate p s a
  obtain ⟨B, hb⟩ := isolate q t a
  rw [isolate_word M p s a (A ∪ B) (fun x hx z =>
    ha x hx (fun i hi => z i (mem_union_left _ hi))),
    isolate_word N q t a (A ∪ B) (fun x hx z =>
    hb x hx (fun i hi => z i (mem_union_right _ hi)))]
  exact masks _ _ _ _ _ _ h _ _


section FixedTable

omit [Fintype S] in
/-- When the possible words are known, both signs of a discrepancy
need a place in that same table. Positivity is unnecessary here. -/
theorem first_on_fixed_table (M N : V → Operator S) (p : V → I → Prop)
    (s : Finset V) (T : Finset I)
    (h : ∀ U ⊆ T, U.card < T.card → joint M p s U = joint N p s U)
    (ne : joint M p s T ≠ joint N p s T) : 2^T.card ≤ s.card := by
  induction T using Finset.induction_on generalizing s with
  | empty =>
    have hs : s.Nonempty := nonempty_iff_ne_empty.mpr (fun he => ne (by simp [he]))
    simpa using card_pos.mpr hs
  | @insert i T hi ih =>
    let a := fun x => p x i
    let s0 := s.filter a
    let s1 := s.filter fun x => ¬a x
    have same (U : Finset I) (hu : U ⊆ T) : joint M p s U = joint N p s U :=
      h U (hu.trans (subset_insert _ _))
        (lt_of_le_of_lt (card_le_card hu) (card_lt_card (ssubset_insert hi)))
    have yes (U : Finset I) (hu : U ⊆ T) (lt : U.card < T.card) :
        joint M p s0 U = joint N p s0 U := by
      rw [(split M p s i U).1, (split N p s i U).1]
      apply h _ (insert_subset_insert i hu)
      rw [card_insert_of_notMem hi]
      exact lt_of_le_of_lt (card_insert_le _ _) (Nat.succ_lt_succ lt)
    have no (U : Finset I) (hu : U ⊆ T) (lt : U.card < T.card) :
        joint M p s1 U = joint N p s1 U := by
      have ha := (split M p s i U).2
      rw [yes U hu lt, same U hu] at ha
      exact add_left_cancel (ha.trans (split N p s i U).2.symm)
    have ne0 : joint M p s0 T ≠ joint N p s0 T := by
      rw [(split M p s i T).1, (split N p s i T).1]
      exact ne
    have ne1 : joint M p s1 T ≠ joint N p s1 T := by
      intro eq
      have ha := (split M p s i T).2
      rw [eq, same T (Subset.refl _)] at ha
      exact ne0 (add_right_cancel (ha.trans (split N p s i T).2.symm))
    have size : s0.card + s1.card = s.card := card_filter_add_card_filter_not a
    rw [card_insert_of_notMem hi, pow_succ, Nat.mul_two, ← size]
    exact Nat.add_le_add (ih s0 yes ne0) (ih s1 no ne1)

omit [Fintype S] in
theorem fixed_table_unique (M N : V → Operator S) (p : V → I → Prop)
    (s : Finset V) (k : ℕ) (small : s.card < 2^(k+1))
    (h : ∀ T : Finset I, T.card ≤ k → joint M p s T = joint N p s T) :
    ∀ a, word M p s a = word N p s a := by
  apply recover_words
  intro T
  by_contra ne
  let bad := T.powerset.filter fun U => joint M p s U ≠ joint N p s U
  have hb : T ∈ bad := mem_filter.mpr ⟨mem_powerset.mpr (Subset.refl _),ne⟩
  obtain ⟨U,hu,hmin⟩ := exists_min_image bad Finset.card ⟨T,hb⟩
  obtain ⟨hut,hn⟩ := mem_filter.mp hu
  have big : k < U.card := lt_of_not_ge fun c => hn (h U c)
  have hd := first_on_fixed_table M N p s U (by
    intro B hB lt
    by_contra hne
    exact Nat.not_le.mpr lt (hmin B (mem_filter.mpr
      ⟨mem_powerset.mpr (hB.trans (mem_powerset.mp hut)),hne⟩))) hn
  exact Nat.not_lt_of_ge ((Nat.pow_le_pow_right (by decide : 0 < 2) big).trans hd) small

private def probUnit (M : V → Operator S) (ρ : Density S) (x : V) : Operator Unit :=
  ρ.expect (M x) • (1 : Operator Unit)

private theorem as_prob (M : V → Operator S) (ρ : Density S) (s : Finset V) :
    (∑ x ∈ s, probUnit M ρ x) = ρ.expect (∑ x ∈ s, M x) • (1 : Operator Unit) := by
  simp only [probUnit, ← Finset.sum_smul, Density.expect, Matrix.mul_sum, Matrix.trace_sum,
    Complex.re_sum]

/-- If a calibrated detector has fewer than 2^(k+1) possible outcomes,
k-reader tests retain its full ability to discriminate input states. -/
theorem state_readout [DecidableEq S] [Fintype V]
    (M : DDF.Physics.QuantumCore.POVM S V) (p : V → I → Prop) (ρ σ : Density S)
    (k : ℕ) (small : Fintype.card V < 2^(k+1))
    (agree : ∀ T : Finset I, T.card ≤ k →
      ρ.expect (joint M.effect p univ T) = σ.expect (joint M.effect p univ T)) :
    ∀ a, ρ.expect (word M.effect p univ a) = σ.expect (word M.effect p univ a) := by
  intro a
  have hw := fixed_table_unique (probUnit M.effect ρ) (probUnit M.effect σ) p
    univ k (by simpa using small) (by
      intro T ht
      unfold joint
      rw [as_prob, as_prob]
      exact congrArg (fun c : ℝ => c • (1 : Operator Unit)) (agree T ht)) a
  unfold word at hw ⊢
  rw [as_prob,as_prob] at hw
  have e := congrArg (fun A : Operator Unit => A () ()) hw
  simpa only [Matrix.smul_apply, Matrix.one_apply_eq, Complex.real_smul, mul_one,
    Complex.ofReal_inj] using e

end FixedTable

section Measurements

variable [DecidableEq S] [Fintype V] [Fintype W]

/-- Only the first POVM has a budget. The other may use any finite number
of outcomes, including extra outcomes with the same visible word. -/
theorem povm_unique (M : DDF.Physics.QuantumCore.POVM S V) (N : DDF.Physics.QuantumCore.POVM S W)
    (p : V → I → Prop) (q : W → I → Prop) (k : ℕ)
    (budget : (∑ i, (M.effect i).rank) + 1 < Fintype.card S + 2^k)
    (agree : ∀ U : Finset I, U.card ≤ k →
      joint M.effect p univ U = joint N.effect q univ U) :
    ∀ a, word M.effect p univ a = word N.effect q univ a := by
  exact recover_words _ _ _ _ _ _ (recover_intersections M.effect N.effect p q
    M.positive N.positive univ univ k (by rwa [M.complete, rank_one]) agree)

/-- The same conclusion for arbitrary residual systems on the second
device. With scalar rows on the first, one unit of cost per row suffices. -/
theorem device_unique {R : Type} [Fintype R]
    (M : Device S Unit V) (N : Device S R W)
    (p : V → I → Prop) (q : W → I → Prop) (k : ℕ)
    (budget : Fintype.card V + 1 < Fintype.card S + 2^k)
    (agree : ∀ U : Finset I, U.card ≤ k →
      joint M.effect p univ U = joint N.effect q univ U) :
    ∀ a, word M.effect p univ a = word N.effect q univ a := by
  have le : ∑ i, (M.effect i).rank ≤ Fintype.card V := by
    calc
      _ ≤ ∑ _ : V, (1:ℕ) := by
        refine sum_le_sum fun i _ => ?_
        rw [Device.effect, rank_conjTranspose_mul_self]
        simpa using rank_le_card_height (M.K i)
      _ = _ := by simp
  exact povm_unique ⟨M.effect, fun _ => posSemidef_conjTranspose_mul_self _, M.complete⟩
    ⟨N.effect, fun _ => posSemidef_conjTranspose_mul_self _, N.complete⟩
    p q k (lt_of_le_of_lt (Nat.succ_le_succ le) budget) agree

end Measurements

section Incidence

variable [Fintype V] [Fintype W]

omit [Fintype S] in
/-- When a cause has its own response word, a nonzero word effect
records its presence, independently of the weight assigned to it. -/
private theorem visible (M : V → Operator S) (p : V → I → Prop)
    (live : ∀ x, M x ≠ 0) (distinct : Function.Injective p) (a : I → Prop) :
    a ∈ Set.range p ↔ word M p univ a ≠ 0 := by
  constructor
  · rintro ⟨x,rfl⟩
    have eq : (univ.filter fun y => p y = p x) = ({x} : Finset V) := by
      ext y
      simp [distinct.eq_iff]
    rw [word, eq, sum_singleton]
    exact live x
  · intro hn
    by_contra h
    have eq : (univ.filter fun y => p y = a) = ∅ :=
      eq_empty_of_forall_notMem (fun y hy => h ⟨y,(mem_filter.mp hy).2⟩)
    exact hn (by rw [word, eq, sum_empty])

variable [DecidableEq S]

/-- The quantum budget determines an incidence order if all causes
are active outcomes with distinct profiles on each side. -/
theorem recover_order (G : Incidence V I) (H : Incidence W I)
    (M : DDF.Physics.QuantumCore.POVM S V) (N : DDF.Physics.QuantumCore.POVM S W)
    (lm : ∀ x, M.effect x ≠ 0) (ln : ∀ y, N.effect y ≠ 0)
    (dg : Function.Injective G.onEdge) (dh : Function.Injective H.onEdge)
    (k : ℕ) (budget : (∑ i, (M.effect i).rank) + 1 < Fintype.card S + 2^k)
    (agree : ∀ U : Finset I, U.card ≤ k →
      joint M.effect G.onEdge univ U = joint N.effect H.onEdge univ U) :
    SameOrder G H := by
  have hw := povm_unique M N G.onEdge H.onEdge k budget agree
  have e : Set.range G.onEdge = Set.range H.onEdge := by
    ext a
    rw [visible _ _ lm dg, visible _ _ ln dh, hw]
  let f := (Equiv.ofInjective G.onEdge dg).trans (Set.equivOfEq e)
  let g := Equiv.ofInjective H.onEdge dh
  apply (recovery G H).mpr
  refine ⟨f.trans g.symm, Equiv.refl I, ?_⟩
  intro x j
  have eq : H.onEdge (g.symm (f x)) = G.onEdge x :=
    congrArg Subtype.val (g.apply_symm_apply (f x))
  change G.onEdge x j ↔ H.onEdge (g.symm (f x)) j
  rw [eq]

/-- Positive relative weights can be unequal, and can differ between
candidate models. The one-dimensional POVM is the actual specialization. -/
def asMeasurement (w : V → ℝ) (pos : ∀ x, 0 < w x) (total : ∑ x, w x = 1) :
    DDF.Physics.QuantumCore.POVM Unit V where
  effect x := w x • (1 : Operator Unit)
  positive x := PosSemidef.one.smul (pos x).le
  complete := by rw [← Finset.sum_smul, total, one_smul]

private theorem live_scalar (w : V → ℝ) (pos : ∀ x, 0 < w x) (total : ∑ x, w x = 1)
    (x : V) : (asMeasurement w pos total).effect x ≠ 0 := by
  intro hz
  have h := congrArg (fun A : Operator Unit => A () ()) hz
  simp [asMeasurement, Matrix.smul_apply, Complex.real_smul] at h
  exact (pos x).ne' h

/-- The counts in the unweighted theory can be replaced by probability
masses, assuming duplicate profiles are excluded and all weights positive. -/
theorem weighted_order (G : Incidence V I) (H : Incidence W I)
    (w : V → ℝ) (z : W → ℝ) (pw : ∀ x, 0 < w x) (pz : ∀ x, 0 < z x)
    (tw : ∑ x, w x = 1) (tz : ∑ x, z x = 1)
    (dg : Function.Injective G.onEdge) (dh : Function.Injective H.onEdge)
    (k : ℕ) (small : Fintype.card V < 2^k)
    (agree : ∀ U : Finset I, U.card ≤ k →
      (∑ x with ∀ e ∈ U, G.onEdge x e, w x) = ∑ y with ∀ e ∈ U, H.onEdge y e, z y) :
    SameOrder G H := by
  apply recover_order G H (asMeasurement w pw tw) (asMeasurement z pz tz)
    (live_scalar w pw tw) (live_scalar z pz tz) dg dh k
  · have le : ∑ x, ((asMeasurement w pw tw).effect x).rank ≤ Fintype.card V := by
      calc
        _ ≤ ∑ _ : V, (1:ℕ) := by
          refine sum_le_sum fun i _ => ?_
          simpa using rank_le_card_height ((asMeasurement w pw tw).effect i)
        _ = _ := by simp
    rw [Fintype.card_unit]
    omega
  · intro U hu
    simp only [joint, asMeasurement, ← Finset.sum_smul, agree U hu]

end Incidence
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelReconstruction
