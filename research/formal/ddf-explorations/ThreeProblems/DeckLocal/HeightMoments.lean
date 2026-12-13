import DeckLocal.HeightProfiles
import DeckGraphs.EdgeMoments
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! A directed edge and d freely chosen witnesses recover a product of d affine
forms in the four endpoint degrees. The witnesses may coincide. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

variable {n d k : ℕ}

structure Cut where
  constant : ℤ
  outL : ℤ
  inL : ℤ
  outR : ℤ
  inR : ℤ

def Cut.eval (c : Cut) (p q : Degree) : ℤ :=
  c.constant + c.outL*p.1 + c.inL*p.2 + c.outR*q.1 + c.inR*q.2

def weight (cuts : Fin d → Cut) (p q : Degree) : ℤ :=
  ∏ t,(cuts t).eval p q

def edgeMoment (r : Fin n → Fin n → Prop) [DecidableRel r] (cuts : Fin d → Cut) : ℤ :=
  ∑ x,∑ y,if r x y then weight cuts (label r x) (label r y) else 0

def TupleData (r s : Fin n → Fin n → Prop) [DecidableRel r] [DecidableRel s] (m : ℕ) : Prop :=
  ∀ W : (Fin m → Fin m → Bool) → ℕ,
    ∑ f : Fin m → Fin n,W (fun i j => decide (r (f i) (f j))) =
    ∑ f : Fin m → Fin n,W (fun i j => decide (s (f i) (f j)))

private def flag (b : Bool) : ℤ := if b then 1 else 0

private def contribution {α : Type*} (N : ℕ) (c : Cut) (A : α → α → Bool) (i j z : α) : ℤ :=
  c.constant + (N:ℤ)*(c.outL*flag (A i z)+c.inL*flag (A z i)+
    c.outR*flag (A j z)+c.inR*flag (A z j))

private theorem contribution_sum (r : Fin n → Fin n → Prop) [DecidableRel r]
    (c : Cut) (x y : Fin n) :
    ∑ z,contribution n c (fun a b => decide (r a b)) x y z =
      (n:ℤ)*c.eval (label r x) (label r y) := by
  simp only [contribution,flag,decide_eq_true_eq,Finset.sum_add_distrib,
    ← Finset.mul_sum,Finset.sum_boole,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
    nsmul_eq_mul,Cut.eval,label,outDeg,inDeg]
  ring

private def prepare (α : Type*) (d : ℕ) : (Fin (d+2) → α) ≃ α × α × (Fin d → α) :=
  (Fin.consEquiv (fun _ : Fin (d+2) => α)).symm.trans
    (Equiv.prodCongr (Equiv.refl α) (Fin.consEquiv (fun _ : Fin (d+1) => α)).symm)

private def pattern (N : ℕ) (cuts : Fin d → Cut) (A : Fin (d+2) → Fin (d+2) → Bool) : ℤ :=
  if A 0 (Fin.succ 0) then
    ∏ t,contribution N (cuts t) A 0 (Fin.succ 0) t.succ.succ
  else 0

private theorem pattern_sum (r : Fin n → Fin n → Prop) [DecidableRel r] (cuts : Fin d → Cut) :
    ∑ f : Fin (d+2) → Fin n,pattern n cuts (fun a b => decide (r (f a) (f b))) =
      (n:ℤ)^d * edgeMoment r cuts := by
  classical
  let g (x y : Fin n) (t : Fin d) (z : Fin n) :=
    contribution n (cuts t) (fun a b => decide (r a b)) x y z
  let term (v : Fin n × Fin n × (Fin d → Fin n)) : ℤ :=
    if r v.1 v.2.1 then ∏ t,g v.1 v.2.1 t (v.2.2 t) else 0
  calc
    _ = ∑ v,term v := Fintype.sum_equiv (prepare (Fin n) d) _ term (fun f => by
      change (if decide (r (f 0) (f (Fin.succ 0))) = true then _ else _) =
        (if r (f 0) (f (Fin.succ 0)) then _ else _)
      simp only [decide_eq_true_eq]
      rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type,term,edgeMoment,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro x _
      apply Finset.sum_congr rfl
      intro y _
      by_cases h : r x y
      · simp only [ite_eq_left h,←Fintype.prod_sum]
        dsimp only [g]
        simp only [contribution_sum,Finset.prod_mul_distrib,Finset.prod_const,
          Finset.card_univ,Fintype.card_fin,weight]
      · simp [h]

private theorem signed_tuple {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    {m : ℕ} (h : TupleData r s m) (W : (Fin m → Fin m → Bool) → ℤ) :
    ∑ f : Fin m → Fin n,W (fun i j => decide (r (f i) (f j))) =
    ∑ f : Fin m → Fin n,W (fun i j => decide (s (f i) (f j))) := by
  have split (u : Fin n → Fin n → Prop) [DecidableRel u] :
      (∑ f : Fin m → Fin n,W (fun i j => decide (u (f i) (f j)))) =
      ((∑ f : Fin m → Fin n,(W (fun i j => decide (u (f i) (f j)))).toNat : ℕ):ℤ) -
      ((∑ f : Fin m → Fin n,(-W (fun i j => decide (u (f i) (f j)))).toNat : ℕ):ℤ) := by
    push_cast
    rw [←Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro f _
    omega
  rw [split r,split s,h (fun A => (W A).toNat),h (fun A => (-W A).toNat)]

theorem affine_of_tuple {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hn : 0<n) (h : TupleData r s (d+2)) (cuts : Fin d → Cut) :
    edgeMoment r cuts = edgeMoment s cuts := by
  have e := signed_tuple h (pattern n cuts)
  rw [pattern_sum,pattern_sum] at e
  have hp : (n:ℤ)^d ≠ 0 := by positivity
  exact mul_left_cancel₀ hp e

/-- Decks through size k recover arbitrary signed affine products of total degree at most k-2. -/
theorem affine_edge_moment {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hn : 0<n) (h : ∀ j ≤ k, SameDeck r s j) (hd : d+2≤k) (cuts : Fin d → Cut) :
    edgeMoment r cuts = edgeMoment s cuts :=
  affine_of_tuple hn (fun W => DeckGraphs.tupleWeight_of_sameDeck W
    (fun j hj => h j (hj.trans hd))) cuts

#print axioms affine_edge_moment

end DeckLocal.Height
