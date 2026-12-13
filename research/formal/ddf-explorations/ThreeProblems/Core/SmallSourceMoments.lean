import Core.RootedExampleProbe
import DeckLocal.CoreBoundDiscrepancy
import DeckLocal.Separation

/-! The ordinary directed deck identifies a short row list by its mixed
outdegree and two-step incidence scores. Only nonempty rows count toward
the moment budget. -/

namespace ThreeProblems.Core.SmallSource

open Finset DeckFork
open ThreeProblems.Core.RootedExample
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ}
def active (r : Fin n → Fin n → Prop) [DecidableRel r] := univ.filter (fun x => 0 < outDeg r x)

def weight (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) : ℕ :=
  ∑ y, if r x y then inDeg r y else 0

def base (n : ℕ) := n*n+1

def code (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) : ℕ :=
  base n * outDeg r x + weight r x

theorem weight_lt (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    weight r x < base n := by
  have bound (y : Fin n) : (if r x y then inDeg r y else 0) ≤ n := by
    split
    · simpa [inDeg] using (card_le_univ (univ.filter (fun z => r z y)))
    · omega
  have t := sum_le_sum (fun y (_ : y ∈ (univ : Finset (Fin n))) => bound y)
  simpa [weight,base,Nat.lt_succ_iff] using t

theorem decode {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s] {x y : Fin n}
    (h : code r x = code s y) : outDeg r x=outDeg s y ∧ weight r x=weight s y := by
  have hb : 0 < base n := Nat.succ_pos _
  have eqw := congrArg (· % base n) h
  simp only [code,Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt (weight_lt r x),
    Nat.mod_eq_of_lt (weight_lt s y)] at eqw
  refine ⟨?_,eqw⟩
  unfold code at h
  rw [eqw] at h
  exact Nat.eq_of_mul_eq_mul_left hb (Nat.add_right_cancel h)

theorem active_iff (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    x∈active r ↔ ∃ y,r x y := by simp [active,outDeg,card_pos,Finset.Nonempty]

theorem inactive_code (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) (hx : x∉active r) :
    code r x=0 := by
  have no : ∀ y, ¬ r x y := by simpa [active_iff] using hx
  simp [code,outDeg,weight,no]

private def oneSlot : Unit ≃ Fin 1 := Fintype.equivFinOfCardEq (by simp)
private def plusDegree (a : ℤ) : RootProbe 1 :=
  restrictProbe (Sum.map id oneSlot) (lowerDegree (M:=Unit) () (-a))

private theorem plusDegree_value (r : Fin n → Fin n → Prop) [DecidableRel r] (a : ℤ) (y : Fin n) :
    atRoot r (plusDegree a) y = inDeg r y + a := by
  change rooted r (restrictProbe _ _) _ = _
  rw [rooted_reindex,rooted_lowerDegree]
  simp

def rowProbe (n : ℕ) : RootProbe 2 := attach true (plusDegree (base n))

theorem rowProbe_value (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    atRoot r (rowProbe n) x = code r x := by
  rw [rowProbe,atRoot_attach]
  simp only [↓reduceIte,decide_eq_true_eq,plusDegree_value,code,
    Nat.cast_add,Nat.cast_mul,weight,Nat.cast_sum]
  have split (y : Fin n) : (if r x y then (inDeg r y:ℤ) + base n else 0) =
      (if r x y then (base n:ℤ) else 0) + (if r x y then (inDeg r y:ℤ) else 0) := by
    by_cases h : r x y <;> simp [h,add_comm]
  simp only [split,Finset.sum_add_distrib]
  have sd : (∑ y, if r x y then (base n:ℤ) else 0) = (base n:ℤ)*outDeg r x := by
    simp [Finset.sum_ite, outDeg, mul_comm]
  rw [sd]
  congr 1
  apply Finset.sum_congr rfl
  intro y _
  by_cases h : r x y <;> simp [h]

def powerProbe {d : ℕ} (P : RootProbe d) : (j : ℕ) → RootProbe (d*j)
  | 0 => (Tree.one).probe
  | j+1 => mulProbe (powerProbe P j) P

theorem power_value {d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (P : RootProbe d) (x : Fin n) (j : ℕ) :
    atRoot r (powerProbe P j) x = (atRoot r P x)^j := by
  induction j with
  | zero =>
    change atRoot r Tree.one.probe x = _
    rw [Tree.atRoot_probe]
    simp [Tree.value]
  | succ j ih => simp only [powerProbe,atRoot_mulProbe,ih,pow_succ]

theorem raw_powers {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hk : k ≤ n) (j : ℕ) (budget : 1+2*j≤k) :
    ∑ x, (code r x)^j = ∑ y,(code s y)^j := by
  have h := rootTotal_eq deck hk (powerProbe (rowProbe n) j) budget
  simp only [power_value,rowProbe_value] at h
  exact_mod_cast h

theorem card_active {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) : (active r).card = (active s).card := by
  obtain ⟨e,labels⟩ := DeckLocal.Separation.degree_alignment r s profile
  apply Finset.card_bij (fun x _ => e x)
  · intro x hx
    simpa [active,(labels x).1] using hx
  · exact fun _ _ _ _ eq => e.injective eq
  · intro y hy
    obtain ⟨x,rfl⟩ := e.surjective y
    exact ⟨x,by simpa [active,(labels x).1] using hy,rfl⟩

/-- If p rows are nonempty, 2p+1-card comparisons and the degree profile
match every nonempty row's degree and neighbor-degree sum simultaneously. -/
theorem align {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) (deck : SameDeck r s k) (hk : k ≤ n)
    (budget : 1+2*(active r).card ≤ k) :
    ∃ e : ↥(active r) ≃ ↥(active s), ∀ x, outDeg r x.1 = outDeg s (e x).1 ∧
      weight r x.1 = weight s (e x).1 := by
  classical
  let R := ↥(active r)
  let S := ↥(active s)
  have card : Fintype.card R = Fintype.card S := by simpa [R,S] using card_active profile
  have part (v : Fin n → Fin n → Prop) [DecidableRel v] (j : ℕ) (hj : j≠0) :
      (∑ x : ↥(active v), code v x.1^j) = ∑ x, code v x^j := by
    rw [Finset.univ_eq_attach,Finset.sum_attach (active v) (fun x => code v x^j)]
    apply Finset.sum_subset (Finset.subset_univ _)
    intro x _ hx
    simp [inactive_code v x hx,hj]
  have mult := DeckLocal.CoreBound.multiset_eq_of_powers (fun x : R => code r x.1)
    (fun y : S => code s y.1) card (fun j hj => by
      by_cases zero : j=0
      · simp [zero,card]
      · rw [part _ j zero,part _ j zero]
        exact raw_powers deck hk j (by simp [R] at hj; omega))
  let f (x : R) := code r x.1
  let g (y : S) := code s y.1
  have counts (t : ℕ) : Fintype.card {x : R // f x=t} = Fintype.card {y : S // g y=t} := by
    have eq := congrArg (Multiset.count t) mult
    change (univ.val.map f).count t = (univ.val.map g).count t at eq
    simp only [Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at eq
    simpa [Fintype.card_subtype,Function.comp_def,eq_comm] using eq
  let pieces t := Fintype.equivOfCardEq (counts t)
  exact ⟨Equiv.ofFiberEquiv pieces, fun x => decode (Equiv.ofFiberEquiv_map pieces x).symm⟩

#print axioms align

end
end ThreeProblems.Core.SmallSource
