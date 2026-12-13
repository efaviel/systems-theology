import DeckLocal.IdealThreeWide

/-! A two-vertex rooted observation records the sum of the joint degree
codes in a principal ideal together with the degree of its root. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n : ℕ}
def scan (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Fin n) : ℕ :=
  ∑ x, if r x z then rowCode r x else 0

def scanBase (n : ℕ) := (n+1)^3
def scanTag (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Fin n) := scan r z+rowCode r z*scanBase n

theorem scan_lt (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Fin n) : scan r z < scanBase n := by
  have out (x : Fin n) : outDeg r x≤n := by simpa [outDeg] using card_le_univ (univ.filter (r x))
  have inc (x : Fin n) : inDeg r x≤n := by simpa [inDeg] using card_le_univ (univ.filter (r · x))
  have lim (x : Fin n) : rowCode r x≤n+n*(n+1) := Nat.add_le_add (inc x) (Nat.mul_le_mul_right _ (out x))
  have le : scan r z≤∑ _ : Fin n,(n+n*(n+1)) := by
    unfold scan
    refine Finset.sum_le_sum (s := (univ : Finset (Fin n))) (f := fun x => if r x z then rowCode r x else 0) (g := fun _ => n+n*(n+1)) ?_
    intro x _
    split_ifs <;> simp [lim]
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at le
  unfold scanBase
  nlinarith

theorem scanTag_inj {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {x y : Fin n}
    (eqn : scanTag r x=scanTag s y) : rowCode r x=rowCode s y ∧ scan r x=scan s y := by
  unfold scanTag at eqn
  have h := congrArg (·%(scanBase n)) eqn
  simp only [Nat.add_mul_mod_self_right,Nat.mod_eq_of_lt (scan_lt r x),Nat.mod_eq_of_lt (scan_lt s y)] at h
  rw [h] at eqn
  exact ⟨Nat.eq_of_mul_eq_mul_right (by unfold scanBase; positivity : 0<scanBase n) (Nat.add_left_cancel eqn),h⟩

private def indicator (b : Bool) : ℕ := if b then 1 else 0

private def arm {ι : Type*} (n : ℕ) (E A : ι → ι → Bool) (z x w : ι) : ℕ :=
  indicator (A x z)*(indicator (A w x)+indicator (A x w)*(n+1)) +
  if E x w then (indicator (A x z)+indicator (A z x)*(n+1))*scanBase n else 0

private theorem arm_sum (r : Fin n → Fin n → Prop) [DecidableRel r] (z : Fin n) :
    (∑ p : Fin n × Fin n,arm n (fun x w => decide (x=w)) (fun x w => decide (r x w)) z p.1 p.2)=scanTag r z := by
  have inward (x : Fin n) : (∑ w,indicator (decide (r w x)))=inDeg r x := by simp [indicator,inDeg]
  have outward (x : Fin n) : (∑ w,indicator (decide (r x w)))=outDeg r x := by simp [indicator,outDeg]
  have one (x : Fin n) :
      (∑ w,arm n (fun x w : Fin n => decide (x=w)) (fun x w => decide (r x w)) z x w)=
      indicator (decide (r x z))*rowCode r x+
        (indicator (decide (r x z))+indicator (decide (r z x))*(n+1))*scanBase n := by
    unfold arm
    rw [sum_add_distrib,←mul_sum,sum_add_distrib,←sum_mul,inward,outward]
    simp only [decide_eq_true_eq,sum_ite_eq,mem_univ,ite_true]
    rfl
  simp only [Fintype.sum_prod_type,one,sum_add_distrib,←sum_mul,inward,outward,scanTag,scan]
  congr 1
  apply sum_congr rfl
  intro x _
  by_cases rel : r x z <;> simp [indicator,rel]
private abbrev Probes (j : ℕ) := Option (Fin j ⊕ Fin j)
private def scanTest (n j : ℕ) (E A : Probes j → Probes j → Bool) : ℕ :=
  ∏ i,arm n E A none (some (Sum.inl i)) (some (Sum.inr i))

private theorem scan_sum (r : Fin n → Fin n → Prop) [DecidableRel r] (j : ℕ) :
    (∑ f : Probes j → Fin n,scanTest n j (fun x y => decide (f x=f y)) (fun x y => decide (r (f x) (f y))))=
      ∑ z,(scanTag r z)^j := by
  let e : (Probes j → Fin n) ≃ Fin n × (Fin j → Fin n × Fin n) :=
    Equiv.piOptionEquivProd.trans (Equiv.prodCongr (Equiv.refl _)
      ((Equiv.sumArrowEquivProdArrow _ _ _).trans (Equiv.arrowProdEquivProdArrow _ _ _).symm))
  let F (p : Fin n × (Fin j → Fin n × Fin n)) := ∏ i,arm n (fun x y => decide (x=y))
    (fun x y => decide (r x y)) p.1 (p.2 i).1 (p.2 i).2
  calc
    _ = ∑ p,F p := Fintype.sum_equiv e _ _ (fun _ => rfl)
    _ = _ := by
      simp only [Fintype.sum_prod_type,F]
      apply sum_congr rfl
      intro z _
      exact (Fintype.sum_pow (fun p : Fin n × Fin n => arm n (fun x w => decide (x=w))
        (fun x w => decide (r x w)) z p.1 p.2) j).symm.trans (congrArg (·^j) (arm_sum r z))

theorem scan_deck {k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k≤n) (j : ℕ) (budget : 2*j+1≤k) :
    (∑ z,(scanTag r z)^j)=∑ z,(scanTag s z)^j := by
  rw [←scan_sum r j,←scan_sum s j]
  have sz : Fintype.card (Probes j)≤k := by simp [Probes]; omega
  convert! DeckLocal.allMapWeight_eq deck kn (scanTest n j) sz using 2 <;>
    exact congrArg (@Fintype.elems (Probes j → Fin n)) (Subsingleton.elim _ _)

theorem scanTag_congr {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (z : Fin n) : scanTag r z = scanTag s (e z) := by
  have code (x : Fin n) : rowCode r x = rowCode s (e x) :=
    congrArg (tagCode n) (show Height.label r x=Height.label s (e x) from Prod.ext (outDeg_congr e x) (inDeg_congr e x))
  unfold scanTag
  rw [code]
  congr 1
  apply Fintype.sum_equiv e.toEquiv
  intro x
  change (if r x z then rowCode r x else 0)=(if s (e x) (e z) then rowCode s (e x) else 0)
  simp [e.map_rel_iff,code]

#print axioms scan_deck
end DeckLocal.Ideal

