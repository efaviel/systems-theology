module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelProbe

/-!
# Estimates on partial readouts

Parity propagation and regrouping outcomes without any rank promise on the competitor.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace Conditioning
variable {I V W E : Type} [DecidableEq I] [Fintype V] [Fintype W]
  [NormedAddCommGroup E] [InnerProductSpace ℂ E]
variable {M : Table I V E} {N : Table I W E}

def Ends (M : Table I V E) (N : Table I W E) (j : ℕ) (d : ℝ) : Prop :=
  ∀ T : Finset I, T.card ≤ j → ∀ A ⊆ T, ∀ x,
    |M.gap N T A x| ≤ d * ‖x‖^2

variable {T A : Finset I}

theorem drop_bit (s : A ⊆ T) (i : I) (out : i ∉ T) (x : E) :
    M.gap N T A x = M.gap N (insert i T) A x + M.gap N (insert i T) (insert i A) x := by
  have a := M.split_cell (mem_insert_self i T) (notMem_mono s out) x
  have b := N.split_cell (mem_insert_self i T) (notMem_mono s out) x
  rw [erase_insert out] at a b
  unfold gap
  linarith

def sign (A : Finset I) := (-1 : ℝ)^A.card

theorem alternate {j : ℕ} {d : ℝ} (e : Ends M N j d)
    (ct : T.card = j+1) (x : E) (s : A ⊆ T) :
    |M.gap N T A x - sign A * M.gap N T ∅ x| ≤ A.card*(d*‖x‖^2) := by
  induction A using Finset.induction_on with
  | empty => simp [sign]
  | @insert i A h ih =>
    obtain ⟨hi,sub⟩ := insert_subset_iff.mp s
    have st := e (T.erase i) (by rw [card_erase_of_mem hi,ct]; omega) A
      (fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction,sub ha⟩) x
    rw [drop_bit (A:=A) (T:=T.erase i) (fun a ha => mem_erase.mpr ⟨by rintro rfl; contradiction,sub ha⟩) i
      (notMem_erase _ _),insert_erase hi,abs_le] at st
    rw [sign,card_insert_of_notMem h,pow_succ,Nat.cast_add,Nat.cast_one,abs_le]
    have l := ih sub
    rw [sign,abs_le] at l
    constructor <;> linarith

omit [DecidableEq I] in
theorem signs (T : Finset I) (h : T.Nonempty) :
    ∑ w ∈ T.powerset, sign w = 0 := by
  classical
  obtain ⟨i,hi⟩ := h
  rw [← insert_erase hi,sum_powerset_insert (notMem_erase _ _),← sum_add_distrib]
  apply sum_eq_zero
  intro w hw
  unfold sign
  rw [card_insert_of_notMem (notMem_mono (mem_powerset.mp hw) (notMem_erase _ _)),pow_succ]
  ring

omit [DecidableEq I] in
theorem sign_cases (w : Finset I) : sign w = 1 ∨ sign w = -1 := by
  rcases Nat.even_or_odd w.card with e|e
  · exact .inl (e.neg_one_pow)
  · exact .inr (e.neg_one_pow)

def half (T : Finset I) (p : ℝ) := T.powerset.filter fun w => sign w = p

omit [DecidableEq I] in
theorem halves {p : ℝ} (hp : p = 1 ∨ p = -1) {j : ℕ} (ct : T.card = j+1) :
    (half T p).card = 2^j := by
  have z : ∀ w : Finset I, (if sign w = p then (1:ℝ) else 0) = (1 + p * sign w)/2 := by
    intro w
    rcases hp with rfl|rfl <;> rcases sign_cases w with h|h <;> norm_num [h]
  have l : ((half T p).card:ℝ) = (2:ℝ)^j := by
    unfold half
    rw [card_filter,Nat.cast_sum]
    simp only [Nat.cast_ite,Nat.cast_one,Nat.cast_zero,z]
    rw [← sum_div,sum_add_distrib,← mul_sum,signs T (card_pos.mp (by omega)),sum_const,
      nsmul_eq_mul,card_powerset,ct]
    push_cast
    ring
  exact_mod_cast l

theorem vacant (M : Table I V E) {u : Finset (Finset I)} (sub : u ⊆ T.powerset)
    (many : Fintype.card V < u.card) : ∃ w ∈ u, M.bucket T w = ∅ := by
  by_contra! h
  have l : ∑ w ∈ u, (1:ℕ) ≤ ∑ w ∈ T.powerset, (M.bucket T w).card :=
    (sum_le_sum (s := u) (g := fun w => (M.bucket T w).card)
      (fun w hw => card_pos.mpr (h w hw))).trans (sum_le_sum_of_subset_of_nonneg sub
        (fun _ _ _ => Nat.zero_le _))
  simp [sum_bucket] at l
  omega

theorem grow {j : ℕ} {d : ℝ} (hd : 0 ≤ d) (e : Ends M N j d) (few : Fintype.card V < 2^j) :
    Ends M N (j+1) (2*((j:ℝ)+1)*d) := by
  intro S hs w hw x
  let D := d*‖x‖^2
  have dp : 0 ≤ D := by unfold D; positivity
  rcases hs.eq_or_lt with eq|lt
  · have get (p : ℝ) (hp : p = 1 ∨ p = -1) :
        p * M.gap N S ∅ x ≤ ((j:ℝ)+1)*D := by
      obtain ⟨v,hv,z⟩ := vacant M (T:=S) (u:=half S p) (filter_subset ..)
        (by rwa [halves hp eq])
      obtain ⟨m,l⟩ := mem_filter.mp hv
      have s := mem_powerset.mp m
      have a := (abs_le.mp (alternate e eq x s)).1
      rw [gap,mass,z,sum_empty, l] at a
      have c : (v.card:ℝ) ≤ j+1 := by exact_mod_cast (card_le_card s).trans eq.le
      unfold D at *
      linarith [N.nonneg S v x,mul_le_mul_of_nonneg_right c dp]
    have u := abs_le.mp (alternate e eq x hw)
    have r := get 1 (Or.inl rfl)
    have s := get (-1) (Or.inr rfl)
    have c : (w.card:ℝ) ≤ j+1 := by exact_mod_cast (card_le_card hw).trans eq.le
    rw [abs_le]
    unfold D at *
    rcases sign_cases w with a|a <;> rw [a] at u <;> constructor <;>
      linarith [mul_le_mul_of_nonneg_right c dp]
  · apply (e S (by omega) w hw x).trans
    exact mul_le_mul_of_nonneg_right
      (le_mul_of_one_le_left hd (by have := Nat.cast_nonneg (α:=ℝ) j; linarith))
      (sq_nonneg _)

theorem refine_bucket (M : Table I V E) {S B : Finset I} (st : T ⊆ S) (eq : B ∩ T = A) :
    M.bucket S B ⊆ M.bucket T A := by
  intro v hv
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  rw [← eq,← (mem_filter.mp hv).2,inter_assoc,inter_eq_right.mpr st]

def children (S T A : Finset I) := S.powerset.filter fun B => B ∩ T = A

theorem divide (M : Table I V E) {S : Finset I} (st : T ⊆ S) (A : Finset I) (x : E) :
    ∑ B ∈ children S T A, M.mass S B x = M.mass T A x := by
  have f := sum_fiberwise_of_maps_to (s := M.bucket T A) (t := children S T A)
    (g := fun v => M.label v ∩ S)
    (fun v hv => mem_filter.mpr ⟨mem_powerset.mpr inter_subset_right,
      by rw [inter_assoc,inter_eq_right.mpr st]; exact (mem_filter.mp hv).2⟩)
    (fun v => Complex.normSq (M.row v x))
  unfold mass
  rw [← f]
  refine sum_congr rfl (fun B hb => ?_)
  have eq : (M.bucket T A).filter (fun v => M.label v ∩ S = B) = M.bucket S B := by
    ext v
    exact ⟨fun h => mem_filter.mpr ⟨mem_univ _, (mem_filter.mp h).2⟩,fun h =>
      mem_filter.mpr ⟨refine_bucket M st (mem_filter.mp hb).2 h,(mem_filter.mp h).2⟩⟩
  rw [eq]

theorem divide_gap {S : Finset I} (st : T ⊆ S) (A : Finset I) (x : E) :
    ∑ B ∈ children S T A, M.gap N S B x = M.gap N T A x := by
  simp only [gap,sum_sub_distrib,divide _ st]

theorem few_children {S : Finset I} (s : S.card ≤ 5) (T A : Finset I) :
    (children S T A).card ≤ 32 :=
  (card_le_card (filter_subset ..)).trans (by rw [card_powerset]; exact Nat.pow_le_pow_right (by decide) s)
end Conditioning
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
