import DeckLocal.SeventeenCoverageWalk
import Mathlib.Data.Fin.Tuple.Reflection

/-! A separating polynomial for degree histograms on fourteen vertices.
Its values at zero and at positive integers up to thirteen have ratio 833/25.
The first seven power sums therefore recover the first bin at which two
histograms could differ, including bins of zero degrees. -/

namespace DeckLocal.SeventeenCoverage.Spectrum

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

private def base : Fin 8 → ℤ := ![119952,-233520,162988,-54736,9835,-967,49,-1]

private def coefficient (t : Fin 14) (j : Fin 8) : ℤ :=
  ∑ h : Fin 8,if j≤h then base h * (h.val.choose j.val : ℤ) * (-(t.val:ℤ))^(h.val-j.val) else 0

private def score (t x : Fin 14) : ℤ := ∑ j : Fin 8,coefficient t j*(x.val:ℤ)^j.val

private def tail (t x : Fin 14) : ℤ := if t < x then score t x else 0

set_option maxHeartbeats 0 in
private theorem diagonal : ∀ t,score t t=119952 := by decide +kernel

set_option maxHeartbeats 0 in
private theorem tail_bounds : ∀ t x,-3600≤tail t x ∧ tail t x≤3600 := by decide +kernel

private theorem partial_bounds (a : Fin 14 → ℕ) (ha : ∑ x,a x=14) (t : Fin 14) :
    -50400 ≤ ∑ x,(a x:ℤ)*tail t x ∧ (∑ x,(a x:ℤ)*tail t x) ≤ 50400 := by
  have sz : (∑ x,(a x:ℤ))=14 := by exact_mod_cast ha
  constructor
  · calc
      _ = ∑ x,(a x:ℤ)*(-3600) := by rw [←sum_mul,sz]; decide
      _ ≤ _ := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (tail_bounds t x).1 (by positivity)
  · calc
      _ ≤ ∑ x,(a x:ℤ)*3600 := sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (tail_bounds t x).2 (by positivity)
      _ = _ := by rw [←sum_mul,sz]; decide

/-- Fourteen observations on 0 through 13 are identified by their first seven
ordinary power sums. Both arithmetic and the endpoint bounds are over integers. -/
theorem unique (a b : Fin 14 → ℕ) (ha : ∑ x,a x=14) (hb : ∑ x,b x=14)
    (mom : ∀ j : Fin 8,(∑ x,(a x:ℤ)*(x.val:ℤ)^j.val)=∑ x,(b x:ℤ)*(x.val:ℤ)^j.val) :
    a=b := by
  have weighted (w : Fin 14 → ℕ) (t : Fin 14) :
      (∑ x,(w x:ℤ)*score t x)=∑ j : Fin 8,coefficient t j*(∑ x,(w x:ℤ)*(x.val:ℤ)^j.val) := by
    simp only [score,mul_sum]
    rw [sum_comm]
    apply sum_congr rfl
    intro j _
    apply sum_congr rfl
    intro x _
    ring
  have equal (t : Fin 14) : (∑ x,(a x:ℤ)*score t x)=∑ x,(b x:ℤ)*score t x := by
    simp only [weighted,mom]
  have each (v : ℕ) : ∀ t : Fin 14,t.val=v → a t=b t := by
    induction v using Nat.strong_induction_on with
    | ind v ih =>
      intro t ht
      have head (x : Fin 14) (small : x < t) : a x=b x := ih x.val (ht ▸ small) x rfl
      have term (x : Fin 14) : ((a x:ℤ)-b x)*score t x =
          (if x=t then ((a t:ℤ)-b t)*119952 else 0)+(a x:ℤ)*tail t x-(b x:ℤ)*tail t x := by
        rcases lt_trichotomy x t with low|eq|hi
        · simp [low.ne,tail,not_lt_of_ge low.le,head x low]
        · subst x
          simp [tail,diagonal]
        · simp [hi.ne.symm,tail,hi,sub_mul]
      have boundA := partial_bounds a ha t
      have boundB := partial_bounds b hb t
      have cancel : (∑ x,((a x:ℤ)-b x)*score t x)=0 := by simp only [sub_mul,sum_sub_distrib,equal,sub_self]
      simp only [term,sum_sub_distrib,sum_add_distrib,sum_ite_eq',mem_univ,ite_true] at cancel
      omega
  exact funext fun t => each t.val t rfl

private def star (d : ℕ) (R : Fin (d+1) → Fin (d+1) → Bool) : ℕ :=
  ∏ j : Fin d,if R 0 j.succ then 1 else 0

private theorem star_sum {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (d : ℕ) :
    (∑ f : Fin (d+1) → Fin n,star d (fun i j => decide (r (f i) (f j))))=∑ x,(outDeg r x)^d := by
  let e := (Fin.consEquiv (fun _ : Fin (d+1) => Fin n)).symm
  calc
    _ = ∑ p : Fin n × (Fin d → Fin n),∏ j : Fin d,if r p.1 (p.2 j) then 1 else 0 :=
      Fintype.sum_equiv e _ _ (fun f => by
        simp [e,Fin.consEquiv,star,Fin.tail]
        apply prod_congr rfl
        intro j _
        by_cases h : r (f 0) (f j.succ) <;> simp [h])
    _ = _ := by
      simp only [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro x _
      rw [←Fintype.sum_pow (fun y : Fin n => if r x y then (1:ℕ) else 0)]
      simp [outDeg,sum_boole]

theorem power {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (cap : k≤n) (d : ℕ) (room : d+1≤k) :
    (∑ x,(outDeg r x)^d)=∑ x,(outDeg s x)^d := by
  rw [←star_sum r d,←star_sum s d]
  convert! DeckLocal.allMapWeight_eq deck cap (fun _ A => star d A) (by simpa using room) using 2 <;>
    exact congrArg (@Fintype.elems (Fin (d+1) → Fin n)) (Subsingleton.elim _ _)

#print axioms unique
#print axioms power

end DeckLocal.SeventeenCoverage.Spectrum

