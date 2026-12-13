import FastMoments.Data
import Core.ThreeRows

namespace FastMoments.Observables

open Finset Chart Four Data
open ThreeProblems.Core.SmallSource
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

set_option maxHeartbeats 3000000

variable {n : ℕ} {r s : Rel n} [DecidableRel r] [DecidableRel s]

structure Input (r s : Rel n) [DecidableRel r] [DecidableRel s] : Prop where
  deck : SameDeck r s 9
  fit : 9 ≤ n
  four : (active r).card = 4
  size : (active r).card = (active s).card

private theorem unaverage (a : Labels r V) (b : Labels s V)
    (P : Labels r V → ℤ) (Q : Labels s V → ℤ)
    (hp : ∀ l, P l = P a) (hq : ∀ l, Q l = Q b) (h : ∑ l, P l = ∑ l, Q l) : P a = Q b := by
  let t := a.symm.trans b
  let e : Labels r V ≃ Labels s V := Equiv.equivCongr (Equiv.refl _) t
  have cs := Fintype.card_congr e
  have pos : 0 < Fintype.card (Labels r V) := Fintype.card_pos_iff.mpr ⟨a⟩
  rw [sum_congr rfl (fun l _ => hp l), sum_congr rfl (fun l _ => hq l)] at h
  simp only [sum_const,card_univ,nsmul_eq_mul,← cs] at h
  exact mul_left_cancel₀ (by exact_mod_cast pos.ne') h

private theorem two_sums {L T : Type} [Fintype L] [Fintype T] (f : L → V → V → ℤ) (g : T → V → V → ℤ)
    (same : ∀ i j, ∑ l, f l i j = ∑ l, g l i j) :
    (∑ l, ∑ i, ∑ j, f l i j) = ∑ l, ∑ i, ∑ j, g l i j := by
  rw [sum_comm, sum_comm (s := (univ : Finset T))]
  apply sum_congr rfl
  intro i _
  rw [sum_comm, sum_comm (s := (univ : Finset T))]
  exact sum_congr rfl (fun j _ => same i j)

theorem colors (D : Input r s) (a : Labels r V) (b : Labels s V) :
    ∃ p : Equiv.Perm V, ∀ i, code r a i = code s b (p i) := by
  let power (R : Rel n) [DecidableRel R] (l : Labels R V) (d : ℕ) : ℤ := ∑ i, (code R l i : ℤ)^d
  have inv (R : Rel n) [DecidableRel R] (l m : Labels R V) (d : ℕ) : power R l d = power R m d := by
    obtain ⟨p,rfl⟩ := label_change m l
    simp only [power,code_move]
    exact Equiv.sum_comp p (fun i => (code R m i : ℤ)^d)
  have pm (d : ℕ) (hd : d ≤ Fintype.card V) : (∑ i, code r a i^d) = ∑ i, code s b i^d := by
    have short : Fintype.card (Fin d) + (active r).card ≤ 9 := by
      rw [D.four]; simp at hd ⊢; omega
    have one (i : V) := products r s D.deck D.fit D.size short (fun _ : Fin d => fun T => (colorWeight n i T : ℤ))
    have all : ∑ l, power r l d = ∑ l, power s l d := by
      unfold power
      rw [sum_comm, sum_comm (s := (univ : Finset (Labels s V)))]
      apply sum_congr rfl
      intro i _
      simpa only [cast_code,prod_const,card_univ,Fintype.card_fin] using one i
    have h := unaverage a b (fun l => power r l d) (fun l => power s l d)
      (fun l => inv r l a d) (fun l => inv s l b d) all
    dsimp only [power] at h
    exact_mod_cast h
  have mult := DeckLocal.CoreBound.multiset_eq_of_powers (code r a) (code s b) rfl pm
  have ct (z : ℕ) : Fintype.card {i // code r a i = z} = Fintype.card {i // code s b i = z} := by
    have h := congrArg (Multiset.count z) mult
    simpa only [Fintype.card_subtype, Multiset.count, Multiset.countP_map,
      ← Finset.filter_val, Finset.card_val, Function.comp_def, eq_comm] using h
  let fibers := fun z => Fintype.equivOfCardEq (ct z)
  exact ⟨Equiv.ofFiberEquiv fibers, fun i => (Equiv.ofFiberEquiv_map fibers i).symm⟩

theorem edges (D : Input r s) (a : Labels r V) (b : Labels s V) (d : ℕ) (small : d ≤ 3) :
    orderedMoment d (edge r a) = orderedMoment d (edge s b) := by
  have inv (R : Rel n) [DecidableRel R] (l m : Labels R V) :
      orderedMoment d (edge R l) = orderedMoment d (edge R m) := by
    obtain ⟨p,rfl⟩ := label_change m l
    rw [show edge R (p.trans m) = (fun i j => edge R m (p i) (p j)) from
      funext fun i => funext fun j => edge_move R m p i j]
    exact ordered_move _ _ _
  apply unaverage a b (fun l => orderedMoment d (edge r l)) (fun m => orderedMoment d (edge s m))
    (fun l => inv r l a) (fun m => inv s m b)
  apply two_sums
  intro i j
  by_cases same : i = j
  · simp [same]
  · have short : Fintype.card (Fin d) + (active r).card ≤ 9 := by simp [D.four]; omega
    have h := products r s D.deck D.fit D.size short (fun _ : Fin d => fun T => (binary i j T : ℤ))
    simpa only [same, ite_false, cast_total, prod_const, card_univ, Fintype.card_fin] using h

def gate (x a b : ℤ) := (x-a)*(x-b)
def pairSum (f : Matrix4) (c : V → ℕ) (a b : ℤ) : ℤ :=
  ∑ i, ∑ j, (f i j : ℤ) * gate (c i) a b * gate (c j) a b

theorem gated (D : Input r s) (l : Labels r V) (m : Labels s V) (a b : ℤ) :
    pairSum (edge r l) (code r l) a b = pairSum (edge s m) (code s m) a b := by
  have inv (R : Rel n) [DecidableRel R] (e f : Labels R V) :
      pairSum (edge R e) (code R e) a b = pairSum (edge R f) (code R f) a b := by
    obtain ⟨p,rfl⟩ := label_change f e
    unfold pairSum
    apply Fintype.sum_equiv p
    intro i
    apply Fintype.sum_equiv p
    intro j
    rw [edge_move,code_move,code_move]
  apply unaverage l m (fun e => pairSum (edge r e) (code r e) a b)
    (fun f => pairSum (edge s f) (code s f) a b) (fun e => inv r e l) (fun f => inv s f m)
  apply two_sums
  intro i j
  let w (i : V) (T : Finset V) : ℤ := colorWeight n i T
  let k : Fin 5 → Finset V → ℤ := ![fun T => (binary i j T : ℤ), w i, w i, w j, w j]
  let c : Fin 5 → ℤ := ![0,a,b,a,b]
  have h := affine_products r s D.deck D.fit (by have := D.fit; omega) D.size
    (J := Fin 5) (by simp [D.four]) k c
  have val (R : Rel n) [DecidableRel R] (q : Labels R V) :
      (∏ h, (value R q (k h) - c h)) = (edge R q i j : ℤ) * gate (code R q i) a b * gate (code R q j) a b := by
    simp [k,c,w,gate,Fin.prod_univ_succ,cast_code,cast_total,mul_assoc]
  simpa only [val] using h

theorem invariant_mass (D : Input r s) (a : Labels r V) (b : Labels s V) (T : Finset V)
    (stable : ∀ p : Equiv.Perm V, T.map p.toEmbedding = T) : mass r a T = mass s b T := by
  have inv (R : Rel n) [DecidableRel R] (l m : Labels R V) : (mass R l T : ℤ) = mass R m T := by
    obtain ⟨p,rfl⟩ := label_change m l
    rw [mass_move, stable]
  have short : Fintype.card Unit + (active r).card ≤ 9 := by simp [D.four]
  have h := products r s D.deck D.fit D.size short (fun _ : Unit => fun U => (atom T U : ℤ))
  have zz := unaverage a b (fun l => (mass r l T : ℤ)) (fun m => (mass s m T : ℤ))
    (fun l => inv r l a) (fun m => inv s m b)
    (by simpa only [cast_total,Fintype.prod_unique] using h)
  exact_mod_cast zz

#print axioms colors
#print axioms edges
#print axioms gated

end
end FastMoments.Observables
