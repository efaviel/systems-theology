import DeckFork.SeventeenAnchorFlags

/-! Counts of arbitrary signed flags conditional on a directed root pattern.
The root can have arbitrarily many named copies. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {M U V : Type} [Fintype M] [Fintype U] [Fintype V]

theorem conditional_sum (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool)
    (P : Probe (M ⊕ V)) (budget : Fintype.card M + Fintype.card V ≤ k) :
    ∑ a ∈ copies H r,rooted r P a = ∑ a ∈ copies H s,rooted s P a := by
  classical
  have h := observes_of_sameDeck deck hk _ (gate (copyTest H) P) (by simpa using budget)
  rw [total_rooted,total_rooted] at h
  simpa only [rooted_gate,eval_copyTest,ite_mul,one_mul,zero_mul,copies,sum_filter] using h

theorem constant_int {A : Type*} (S : Finset A) (f : A → ℤ) (c : ℤ)
    (first : ∑ x ∈ S,f x=S.card*c) (second : ∑ x ∈ S,f x*f x=S.card*(c*c)) :
    ∀ x ∈ S,f x=c := by
  have zero : ∑ x ∈ S,(f x-c)^2=0 := by
    calc
      _ = ∑ x ∈ S,(f x*f x-(2*c)*f x+c*c) := sum_congr rfl fun x _ => by ring
      _ = 0 := by rw [sum_add_distrib,sum_sub_distrib,←mul_sum,first,second]; simp;ring
  intro x hx
  exact sub_eq_zero.mp ((sum_sq_eq_zero_iff S _).1 zero x hx)

theorem conditional_constant (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool)
    (P : Probe (M ⊕ V)) (c : ℤ) (source : ∀ a,IsCopy H r a → rooted r P a=c)
    (budget : Fintype.card M+2*Fintype.card V≤k) :
    ∀ b,IsCopy H s b → rooted s P b=c := by
  classical
  have count := copy_count_eq deck hk H (by omega)
  have one := conditional_sum deck hk H P (by omega)
  have two := conditional_sum deck hk H (glue P P) (by simp only [Fintype.card_sum]; omega)
  simp only [rooted_glue] at two
  have first : ∑ a ∈ copies H r,rooted r P a=(copies H r).card*c := by
    calc
      _ = ∑ _a ∈ copies H r,c := sum_congr rfl fun a ha => source a (mem_copies.1 ha)
      _ = _ := by simp
  have second : ∑ a ∈ copies H r,rooted r P a*rooted r P a=(copies H r).card*(c*c) := by
    calc
      _ = ∑ _a ∈ copies H r,c*c := sum_congr rfl fun a ha => by rw [source a (mem_copies.1 ha)]
      _ = _ := by simp
  rw [count] at first second
  exact fun b hb => constant_int (copies H s) _ c (one.symm.trans first) (two.symm.trans second) b (mem_copies.2 hb)

def nest {M U V : Type} (P : Probe ((M ⊕ U) ⊕ V)) : Probe (M ⊕ (U ⊕ V)) :=
  restrictProbe (Equiv.sumAssoc M U V) P

omit [Fintype M] in
theorem rooted_nest (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : Probe ((M ⊕ U) ⊕ V)) (a : M → Fin n) :
    rooted r (nest P) a = ∑ x : U → Fin n, rooted r P (Sum.elim a x) := by
  let _ : DecidableEq (U ⊕ V) := fun x y => Classical.propDecidable (x=y)
  unfold rooted nest
  simp only [eval_restrict]
  calc
    _ = ∑ v : (U → Fin n) × (V → Fin n), evalProbe r P
        (Sum.elim (Sum.elim a v.1) v.2) := by
      apply Fintype.sum_equiv (Equiv.sumArrowEquivProdArrow U V (Fin n)) _ _
      intro f
      congr 1
      funext i
      rcases i with (i|u)|v <;> rfl
    _ = _ := Fintype.sum_prod_type _

theorem vertex_sum (F : (Unit → Fin n) → ℤ) :
    ∑ z, F z = ∑ x : Fin n,F (fun _ => x) := by
  apply Fintype.sum_equiv (Equiv.funUnique Unit (Fin n)) _ _
  intro z
  congr 1

def value (r : Fin n → Fin n → Prop) [DecidableRel r] (P : Probe ((M ⊕ Unit) ⊕ V))
    (a : M → Fin n) (x : Fin n) : ℤ := rooted r P (Sum.elim a (fun _ => x))

omit [Fintype M] in
theorem rooted_vertex (r : Fin n → Fin n → Prop) [DecidableRel r] (P : Probe ((M ⊕ Unit) ⊕ V))
    (a : M → Fin n) : rooted r (nest P) a = ∑ x : Fin n,value r P a x := by
  rw [rooted_nest]
  convert! vertex_sum (fun x : Unit → Fin n => rooted r P (Sum.elim a x)) using 1
  · congr 1
    ext; simp

/-- Integral single-vertex indicators survive at every copy of a repeated
anchor. Their names may move from one copy of the anchor to another. -/
theorem conditional_point (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool)
    (P : Probe ((M ⊕ Unit) ⊕ V))
    (source : ∀ a,IsCopy H r a → ∃ v,∀ x,value r P a x=if x=v then 1 else 0)
    (budget : Fintype.card M+2*(1+Fintype.card V)≤k) :
    ∀ b,IsCopy H s b → ∃ v,∀ x,value s P b x=if x=v then 1 else 0 := by
  classical
  have massR (a) (ha : IsCopy H r a) : rooted r (nest P) a=1 := by
    obtain ⟨v,hv⟩ := source a ha
    simp [rooted_vertex,hv]
  have massS := conditional_constant deck hk H (nest P) 1 massR (by simpa using budget)
  have linear := conditional_sum deck hk H (nest P) (by simp only [Fintype.card_sum,Fintype.card_unit]; omega)
  have quadratic := conditional_sum deck hk H (nest (glue P P)) (by simp only [Fintype.card_sum,Fintype.card_unit]; omega)
  simp only [rooted_vertex] at linear quadratic
  have squares (q : Fin n → Fin n → Prop) [DecidableRel q] (a : M → Fin n) (x : Fin n) :
      value q (glue P P) a x = value q P a x * value q P a x := rooted_glue _ _ _ _
  simp only [squares] at quadratic
  have dz (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ a ∈ copies H q, ∑ x,value q P a x*(value q P a x-1)) =
      (∑ a ∈ copies H q, ∑ x,value q P a x*value q P a x) - ∑ a ∈ copies H q, ∑ x,value q P a x := by
    simp only [mul_sub,mul_one,sum_sub_distrib]
  have old : ∑ a ∈ copies H r, ∑ x,value r P a x*(value r P a x-1)=0 := by
    apply sum_eq_zero
    intro a ha
    obtain ⟨v,hv⟩ := source a (mem_copies.1 ha)
    apply sum_eq_zero
    intro x _
    by_cases eq : x=v <;> simp [hv,eq]
  have zero : ∑ b ∈ copies H s, ∑ x,value s P b x*(value s P b x-1)=0 := by
    rwa [dz,←linear,←quadratic,←dz]
  have nonnegative (z : ℤ) : 0≤z*(z-1) := by
    by_cases a : 1≤z
    · exact mul_nonneg (by omega) (by omega)
    · exact mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  intro b hb
  have gap := (sum_eq_zero_iff_of_nonneg (fun a (_ : a ∈ copies H s) =>
    sum_nonneg (fun x (_ : x ∈ univ) => nonnegative (value s P a x)))).1 zero b (mem_copies.2 hb)
  have mass := massS b hb
  rw [rooted_vertex] at mass
  apply pin_of_mass _ mass
  simp only [mul_sub,mul_one,sum_sub_distrib] at gap
  omega

#print axioms conditional_constant
#print axioms conditional_point
end
end DeckFork.SeventeenAnchor

