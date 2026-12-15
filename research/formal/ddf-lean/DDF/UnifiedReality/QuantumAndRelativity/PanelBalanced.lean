module
public import DDF.UnifiedReality.QuantumAndRelativity.PanelRate

/-!
# Sharpness of the conditioning rate

Four symmetric even effects and one odd effect give an exactly computable
singular value. Their perturbation is tested on every pair cell and every
density matrix. A separate one-flip distribution proves the padding cost.
-/

@[expose] public section
set_option autoImplicit false
namespace DDF.UnifiedReality.QuantumAndRelativity.PanelRows
open Finset Module
open scoped InnerProductSpace
noncomputable section
open scoped Classical
open Table

namespace Balanced

variable {τ α d : ℝ}

/-- Coordinates on Hermitian two by two matrices. -/
structure Herm where
  a : ℝ
  b : ℝ
  u : ℝ
  v : ℝ

def Herm.state (X : Herm) : Prop :=
  0 ≤ X.a ∧ 0 ≤ X.b ∧ X.a+X.b = 1 ∧ X.u^2+X.v^2 ≤ X.a*X.b

def norm2 (X : Herm) := X.a^2+X.b^2+2*X.u^2+2*X.v^2

def phase (X : Herm) (i : Fin 4) :=
  if i = 0 then X.u else if i = 1 then -X.u else if i = 2 then X.v else -X.v

/-- Even labels 000,011,101,110 and odd labels 001,010,100,111.
The reference uses α = 0. Scaling the two diagonal terms inversely
keeps the off-diagonal entries fixed. -/
def even (τ α : ℝ) (X : Herm) (i : Fin 4) :=
  (X.a/(1+α)+4*τ^2*(1+α)*X.b+4*τ*phase X i)/4

def odd (τ α : ℝ) (X : Herm) (i : Fin 4) :=
  (X.a-X.a/(1+α))/4 + if i = 3 then (1-4*τ^2*(1+α))*X.b else 0

def total (τ α : ℝ) (X : Herm) (U V : Finset (Fin 4)) :=
  (∑ i ∈ U, even τ α X i) + ∑ i ∈ V, odd τ α X i

def energy (τ : ℝ) (X : Herm) :=
  (∑ i, (even τ 0 X i)^2) + ∑ i, (odd τ 0 X i)^2

theorem formula (τ : ℝ) (X : Herm) : energy τ X =
    (X.a + 4*τ^2*X.b)^2/4+(1-4*τ^2)^2*X.b^2+2*τ^2*(X.u^2+X.v^2) := by
  norm_num [energy,Fin.sum_univ_succ,even,odd,phase]
  ring

theorem floor (ht : 0 < τ) (hu : τ ≤ 1/4) (X : Herm) :
    τ^2 * norm2 X ≤ energy τ X := by
  have le : 4*τ^2 ≤ 1/4 := by nlinarith
  have ta := mul_le_mul_of_nonneg_right le (sq_nonneg X.a)
  have tb := mul_le_mul_of_nonneg_right le (sq_nonneg X.b)
  have sb := mul_le_mul_of_nonneg_right
    (show (4*τ^2)^2 ≤ 1/16 by nlinarith [sq_nonneg τ]) (sq_nonneg X.b)
  rw [formula,norm2]
  linarith only [ta,tb,sb,sq_nonneg (X.a+8*τ^2*X.b),sq_nonneg X.a,sq_nonneg X.b,sq_nonneg (τ^2*X.b)]

theorem exact_floor (ht : 0 < τ) (hu : τ ≤ 1/4) :
    IsLeast {r : ℝ | ∃ X : Herm, 0 < norm2 X ∧ energy τ X = r*norm2 X} (τ^2) := by
  constructor
  · refine ⟨⟨0,0,1,0⟩,by norm_num [norm2],?_⟩
    rw [formula]; norm_num [norm2]; ring
  · rintro r ⟨X,hX,k⟩
    exact le_of_mul_le_mul_right ((floor ht hu X).trans_eq k) hX

theorem positive (ha : 0 ≤ α) (limit : 4*τ^2*(1+α) ≤ 1) {X : Herm} (s : X.state)
    (i : Fin 4) : 0 ≤ even τ α X i ∧ 0 ≤ odd τ α X i := by
  obtain ⟨a,b,_,c⟩ := s
  have e : (phase X i)^2 ≤ X.a*X.b := by
    unfold phase
    split_ifs <;> nlinarith [sq_nonneg X.u,sq_nonneg X.v]
  have h : 0 < 1+α := by linarith
  have f : (X.a/(1+α))*(4*τ^2*(1+α)*X.b) = 4*τ^2*(X.a*X.b) := by field_simp
  have t : (4*τ*phase X i)^2 ≤ (X.a/(1+α)+4*τ^2*(1+α)*X.b)^2 := by
    linarith only [f,mul_le_mul_of_nonneg_left e (sq_nonneg τ),
      sq_nonneg (X.a/(1+α)-4*τ^2*(1+α)*X.b)]
  constructor
  · have h₁ : 0 ≤ X.a/(1+α)+4*τ^2*(1+α)*X.b := by positivity
    unfold even
    nlinarith only [t,h₁]
  · have l : X.a/(1+α) ≤ X.a := div_le_self a (by linarith)
    have k := mul_nonneg (sub_nonneg.mpr limit) b
    unfold odd
    split_ifs <;> linarith

theorem normal (τ α : ℝ) (X : Herm) : total τ α X univ univ = X.a+X.b := by
  norm_num [total,Fin.sum_univ_succ,even,odd,phase]
  ring

theorem rank_one (τ : ℝ) (i : Fin 4) :
    even τ 0 ⟨1,0,0,0⟩ i = 1/4 ∧
    4*even τ 0 ⟨1,0,0,0⟩ i * even τ 0 ⟨0,1,0,0⟩ i =
    (even τ 0 ⟨0,0,1,0⟩ i)^2+(even τ 0 ⟨0,0,0,1⟩ i)^2 := by
  unfold even phase
  split_ifs <;> norm_num <;> ring

theorem swing (τ α : ℝ) (X : Herm) (U V : Finset (Fin 4)) (balance : U.card = V.card) :
    total τ α X U V - total τ 0 X U V =
      (V.card - (if (3:Fin 4) ∈ V then (4:ℝ) else 0))*τ^2*α*X.b := by
  have e (i) : even τ α X i - even τ 0 X i =
      (X.a/(1+α)-X.a)/4 + τ^2*α*X.b := by norm_num [even]; ring
  have o (i) : odd τ α X i - odd τ 0 X i =
      (X.a-X.a/(1+α))/4 + if i = 3 then -4*τ^2*α*X.b else 0 := by
    unfold odd; split_ifs <;> norm_num; ring
  unfold total
  rw [add_sub_add_comm,← sum_sub_distrib,← sum_sub_distrib]
  simp only [e,o,sum_add_distrib,sum_const,nsmul_eq_mul,balance,sum_ite_eq']
  split_ifs <;> ring

theorem panel (τ : ℝ) (ha : 0 ≤ α) {X : Herm} (s : X.state)
    (U V : Finset (Fin 4)) (balance : U.card = V.card) :
    |total τ α X U V - total τ 0 X U V| ≤ 3*τ^2*α := by
  have c : |(V.card:ℝ) - (if (3:Fin 4) ∈ V then (4:ℝ) else 0)| ≤ 3 := by
    rw [abs_le]
    have k := card_le_univ V
    simp at k
    split_ifs with h
    · have l := card_pos.mpr (show V.Nonempty from ⟨3,h⟩)
      have u : (V.card:ℝ) ≥ 1 := by exact_mod_cast l
      have v : (V.card:ℝ) ≤ 4 := by exact_mod_cast k
      constructor <;> linarith
    · have l : V.card < 4 := by
        by_contra! j
        have e : V = univ := eq_univ_of_card V (by simp; omega)
        simp [e] at h
      have u : (V.card:ℝ) ≤ 3 := by exact_mod_cast (show V.card ≤ 3 by omega)
      constructor <;> linarith
  obtain ⟨a,b,n,_⟩ := s
  rw [swing τ α X U V balance,abs_mul,abs_mul,abs_mul,abs_of_nonneg (sq_nonneg τ),
    abs_of_nonneg ha,abs_of_nonneg b]
  apply (mul_le_of_le_one_right (by positivity) (show X.b ≤ 1 by linarith)).trans
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right c (sq_nonneg _)) ha

def shift (τ d : ℝ) := min ((1-4*τ^2)/(4*τ^2)) (d/(3*τ^2))

theorem tune (ht : 0 < τ) (hu : τ ≤ 1/4) (hd : 0 ≤ d) :
    0 ≤ shift τ d ∧ 4*τ^2*(1+shift τ d) ≤ 1 ∧ 3*τ^2*shift τ d ≤ d ∧
    shift τ d/(1+shift τ d) = min (1-4*τ^2) (d/(d+3*τ^2)) := by
  have q : 0 < 4*τ^2 := by positivity
  have r : 0 < 3*τ^2 := by positivity
  have s : 0 ≤ shift τ d := le_min (div_nonneg (by nlinarith) q.le) (by positivity)
  have a : shift τ d * (4*τ^2) ≤ 1-4*τ^2 := (le_div_iff₀ q).mp (min_le_left ..)
  have b : shift τ d * (3*τ^2) ≤ d := (le_div_iff₀ r).mp (min_le_right ..)
  refine ⟨s,by linarith,by linarith,le_antisymm ?_ ?_⟩
  · apply le_min
    · rw [div_le_iff₀ (by positivity)]; linarith
    · rw [div_le_div_iff₀ (by positivity) (by positivity)]; linarith
  rcases min_choice ((1-4*τ^2)/(4*τ^2)) (d/(3*τ^2)) with h|h
  · apply (min_le_left ..).trans
    rw [le_div_iff₀ (by positivity)]
    have e : shift τ d * (4*τ^2) = 1-4*τ^2 := (eq_div_iff q.ne').mp h
    linarith
  · apply (min_le_right ..).trans
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    have e : shift τ d * (3*τ^2) = d := (eq_div_iff r.ne').mp h
    linarith

theorem inverse_square (ht : 0 < τ) (hu : τ ≤ 1/4) (hd : 0 ≤ d) :
    let α := shift τ d
    (∀ X : Herm, X.state → (∀ i, 0 ≤ even τ α X i ∧ 0 ≤ odd τ α X i) ∧
      total τ α X univ univ = 1 ∧ ∀ U V : Finset (Fin 4), U.card = V.card →
        |total τ α X U V-total τ 0 X U V| ≤ d) ∧
    total τ α ⟨1,0,0,0⟩ ∅ univ - total τ 0 ⟨1,0,0,0⟩ ∅ univ =
      min (1-4*τ^2) (d/(d+3*τ^2)) := by
  obtain ⟨s,limit,b,e⟩ := tune ht hu hd
  constructor
  · intro X h
    exact ⟨positive s limit h,(normal ..).trans h.2.2.1,
      fun U V z => (panel τ s h U V z).trans b⟩
  · rw [← e]
    norm_num [total,Fin.sum_univ_succ,odd]
    have h : 0 < 1+shift τ d := by linarith
    field_simp
    ring

/-- Read bit j of the even or odd word with index i. -/
def bit (oddSide : Bool) (i : Fin 4) (j : Fin 3) : Bool :=
  let a := decide (2 ≤ i.val)
  let b := decide (i.val % 2 = 1)
  if j = 0 then a else if j = 1 then b else (a ^^ b ^^ oddSide)

def select (s : Bool) (j k : Fin 3) (u v : Bool) :=
  univ.filter fun i => bit s i j = u ∧ bit s i k = v

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1200000 in
theorem parity : ∀ (j k : Fin 3) (u v : Bool),
    (select false j k u v).card = (select true j k u v).card := by
  decide

theorem all_pairs (ht : 0 < τ) (hu : τ ≤ 1/4) (hd : 0 ≤ d)
    {X : Herm} (s : X.state) (j k : Fin 3) (u v : Bool) :
    let U := select false j k u v
    let V := select true j k u v
    |total τ (shift τ d) X U V - total τ 0 X U V| ≤ d :=
  ((inverse_square ht hu hd).1 X s).2.2 _ _ (parity j k u v)

/-- Each padding position flips with weight q. At most one flips on a shot.
A test is described by its answer on the zero string and the positions
whose single flip changes that answer. -/
def pad (m : ℕ) (d : ℝ) := min (d/2) (1/(m:ℝ))

def accept {m : ℕ} (q : ℝ) (base : Bool) (J : Finset (Fin m)) :=
  if base then 1 - J.card*q else J.card*q

theorem padding (m : ℕ) (hd : 0 ≤ d) :
    0 ≤ pad m d ∧ (m:ℝ)*pad m d = min 1 (m*d/2) ∧
    (∀ (base : Bool) (J : Finset (Fin m)), 0 ≤ accept (pad m d) base J ∧
      accept (pad m d) base J ≤ 1 ∧ (J.card ≤ 2 → ∀ p : ℝ, 0 ≤ p → p ≤ 1 →
        |p*accept (pad m d) base J - p*accept 0 base J| ≤ d)) ∧
    accept (pad m d) false (univ : Finset (Fin m)) = min 1 (m*d/2) := by
  have s : 0 ≤ pad m d := le_min (by positivity) (by positivity)
  have e : (m:ℝ)*pad m d = min 1 (m*d/2) := by
    by_cases z : m = 0
    · simp [z]
    have n : 0 < (m:ℝ) := by exact_mod_cast Nat.pos_of_ne_zero z
    unfold pad
    rw [mul_min_of_nonneg _ _ n.le,min_comm]
    congr 1
    · field_simp
    · ring
  refine ⟨s,e,?_,by simpa [accept] using e⟩
  intro base J
  have l : (J.card:ℝ)*pad m d ≤ 1 := by
    have c : J.card ≤ m := by simpa using card_le_univ J
    exact (mul_le_mul_of_nonneg_right (by exact_mod_cast c) s).trans (e.le.trans (min_le_left ..))
  have k := mul_nonneg (Nat.cast_nonneg (α:=ℝ) J.card) s
  refine ⟨by cases base <;> simp [accept] <;> linarith,
    by cases base <;> simp [accept] <;> linarith,?_⟩
  intro c p hp hu
  have r : (J.card:ℝ)*pad m d ≤ d := by
    have hc : (J.card:ℝ) ≤ 2 := by exact_mod_cast c
    linarith [mul_le_mul_of_nonneg_right hc s,show pad m d ≤ d/2 from min_le_left ..]
  rw [abs_le]
  cases base <;> simp only [accept,Bool.false_eq_true,ite_false,ite_true] <;>
    constructor <;> linarith [mul_le_of_le_one_left k hu,mul_nonneg hp k]

/-- The two explicit event gaps together attain the joint rate. -/
theorem lower_rate (m : ℕ) (ht : 0 < τ) (hu : τ ≤ 1/4) (hd : 0 ≤ d) :
    min 1 (((m:ℝ)+3)*d+d/τ^2)/7 ≤
      max (total τ (shift τ d) ⟨1,0,0,0⟩ ∅ univ - total τ 0 ⟨1,0,0,0⟩ ∅ univ)
        (accept (pad m d) false (univ : Finset (Fin m))) := by
  rw [(inverse_square ht hu hd).2,(padding m hd).2.2.2]
  let r := max (min (1-4*τ^2) (d/(d+3*τ^2))) (min 1 (m*d/2))
  change _ ≤ r
  by_cases high : 1/7 ≤ r
  · exact (div_le_div_of_nonneg_right (min_le_left ..) (by norm_num : (0:ℝ) ≤ 7)).trans high
  have z : d/(d+3*τ^2) ≤ r := by
    have k : min (1-4*τ^2) (d/(d+3*τ^2)) ≤ r := le_max_left ..
    exact (min_le_iff.mp k).resolve_left (by nlinarith)
  have w : m*d/2 ≤ r := by
    have k : min 1 (m*d/2) ≤ r := le_max_right ..
    exact (min_le_iff.mp k).resolve_left (by linarith)
  have p : 0 ≤ r := (show 0 ≤ d/(d+3*τ^2) by positivity).trans z
  rw [div_le_iff₀ (by positivity)] at z
  have b : d/τ^2 ≤ 4*r := by
    rw [div_le_iff₀ (by positivity)]
    linarith [mul_le_mul_of_nonneg_right (show r ≤ 1/7 by linarith) hd,
      show 0 ≤ r*τ^2 by positivity]
  have c : 3*d ≤ r := by
    have l := (div_le_iff₀ (by positivity)).mp b
    linarith [mul_le_mul_of_nonneg_left (show τ^2 ≤ 1/16 by nlinarith) p]
  linarith [min_le_right (1:ℝ) (((m:ℝ)+3)*d+d/τ^2)]
end Balanced
end
end DDF.UnifiedReality.QuantumAndRelativity.PanelRows
end
