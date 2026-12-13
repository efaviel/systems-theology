import Core.SmallSourceMoments

/-! Additional source observables identify the predecessor count of each
nonempty row and detect any successor which is itself a nonempty row. -/

namespace ThreeProblems.Core.SmallSource

open Finset DeckFork
open ThreeProblems.Core.RootedExample
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ}
def forward (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) : ℕ :=
  ∑ y, if r x y then outDeg r y else 0

def rich (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :=
  (code r x*base n+outDeg r x*inDeg r x)*base n+forward r x

private theorem forward_lt (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    forward r x<base n := by
  have bound (y : Fin n) : (if r x y then outDeg r y else 0) ≤ n := by
    split
    · simpa [outDeg] using (card_le_univ (univ.filter (r y)))
    · omega
  have h := sum_le_sum (fun y (_ : y∈(univ : Finset (Fin n))) => bound y)
  simpa [forward,base,Nat.lt_succ_iff] using h

private theorem prod_lt (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    outDeg r x * inDeg r x < base n := by
  have a : outDeg r x ≤ n := by simpa [outDeg] using card_le_univ (univ.filter (r x))
  have b : inDeg r x ≤ n := by simpa [inDeg] using card_le_univ (univ.filter (fun z => r z x))
  exact Nat.lt_succ_of_le (Nat.mul_le_mul a b)

private theorem digits {b x y z w : ℕ} (pos : 0<b) (hy : y<b) (hw : w<b)
    (h : x*b+y=z*b+w) : x=z ∧ y=w := by
  have hyw := congrArg (·%b) h
  simp only [Nat.mul_add_mod_self_right,Nat.mod_eq_of_lt hy,Nat.mod_eq_of_lt hw] at hyw
  rw [hyw] at h
  exact ⟨Nat.eq_of_mul_eq_mul_right pos (Nat.add_right_cancel h),hyw⟩

theorem read_rich {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (x : ↥(active r)) (y : ↥(active s)) (h : rich r x.1=rich s y.1) :
    outDeg r x.1=outDeg s y.1 ∧ weight r x.1=weight s y.1 ∧
    inDeg r x.1=inDeg s y.1 ∧ forward r x.1=forward s y.1 := by
  have pos : 0<base n := Nat.succ_pos _
  obtain ⟨p,F⟩ := digits pos (forward_lt r _) (forward_lt s _) h
  obtain ⟨q,M⟩ := digits pos (prod_lt r _) (prod_lt s _) p
  obtain ⟨D,W⟩ := decode q
  rw [← D] at M
  exact ⟨D,W,Nat.eq_of_mul_eq_mul_left ((mem_filter.mp x.2).2) M,F⟩

private def bindDigits {d : ℕ} (n : ℕ) (P Q : RootProbe d) : RootProbe d :=
  fun E A => P E A*(base n)+Q E A

private theorem val_bind {d : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (P Q : RootProbe d)
    (x : Fin n) : atRoot r (bindDigits n P Q) x = atRoot r P x*base n+atRoot r Q x := by
  unfold atRoot rooted
  rw [Finset.sum_mul,←Finset.sum_add_distrib]
  rfl

private def past : Tree := .pred .one
private def future : Tree := .succ .one

private theorem trees (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    past.value r x=inDeg r x ∧ future.value r x=outDeg r x := by
  constructor <;> simp [past,future,Tree.value,inDeg,outDeg,Finset.sum_boole]

def richProbe (n : ℕ) : RootProbe 2 :=
  bindDigits n (bindDigits n (rowProbe n) (Tree.fork future past).probe) (Tree.succ future).probe

theorem val_rich (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    atRoot r (richProbe n) x=rich r x := by
  let P : RootProbe 2 := (Tree.fork future past).probe
  let Q : RootProbe 2 := (Tree.succ future).probe
  have p : atRoot r P x = (outDeg r x : ℤ)*inDeg r x := by
    calc
      _ = (Tree.fork future past).value r x := Tree.atRoot_probe _ _ _
      _ = _ := by change future.value r x * past.value r x = _; rw [(trees r x).1,(trees r x).2]
  have q : atRoot r Q x = forward r x := by
    calc
      _ = (Tree.succ future).value r x := Tree.atRoot_probe _ _ _
      _ = _ := by
        change (∑ y, if r x y then future.value r y else 0) = _
        simp only [forward,Nat.cast_sum]
        apply Finset.sum_congr rfl
        intro y _
        by_cases h : r x y <;> simp [h,(trees r y).2]
  calc
    _ = atRoot r (bindDigits n (rowProbe n) P) x*base n + atRoot r Q x :=
      val_bind (d:=2) r (bindDigits n (rowProbe n) P) Q x
    _ = _ := by
      rw [val_bind (d:=2) r (rowProbe n) P x, rowProbe_value, p, q]
      simp [rich]

theorem forward_pos (r : Fin n → Fin n → Prop) [DecidableRel r] (x : Fin n) :
    0<forward r x ↔ ∃ y∈active r, r x y := by
  classical
  simp only [forward,Finset.sum_pos_iff_of_nonneg (fun _ _ => Nat.zero_le _),mem_univ,
    true_and,active,mem_filter]
  constructor
  · rintro ⟨y,hy⟩
    by_cases rel : r x y
    · exact ⟨y,by simpa [rel] using hy,rel⟩
    · simp [rel] at hy
  · rintro ⟨y,hy,rel⟩
    exact ⟨y,by simpa [rel] using hy⟩

theorem align_rich {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (profile : degreeProfile r=degreeProfile s) (deck : SameDeck r s k) (hk : k≤n)
    (budget : 1+2*(active r).card≤k) :
    ∃ e : ↥(active r) ≃ ↥(active s), ∀ x, rich r x.1=rich s (e x).1 := by
  classical
  let R := ↥(active r)
  let S := ↥(active s)
  have card : Fintype.card R = Fintype.card S := by simpa [R,S] using card_active profile
  have part (v : Fin n → Fin n → Prop) [DecidableRel v] (j : ℕ) (hj : j≠0) :
      (∑ x : ↥(active v), rich v x.1^j) = ∑ x, rich v x^j := by
    rw [univ_eq_attach,sum_attach (active v) (fun x => rich v x^j)]
    apply sum_subset (subset_univ _)
    intro x _ hx
    have no : ∀ y,¬v x y := by simpa [active_iff] using hx
    simp [rich,inactive_code v x hx,forward,outDeg,no,hj]
  have mult := DeckLocal.CoreBound.multiset_eq_of_powers (fun x : R => rich r x.1)
    (fun y : S => rich s y.1) card (fun j hj => by
      by_cases zero : j=0
      · simp [zero,card]
      · rw [part _ j zero,part _ j zero]
        have h := rootTotal_eq deck hk (powerProbe (richProbe n) j) (by simp [R] at hj; omega)
        simp only [power_value,val_rich] at h
        exact_mod_cast h)
  let f (x : R) := rich r x.1
  let g (y : S) := rich s y.1
  have counts (t : ℕ) : Fintype.card {x : R // f x=t} = Fintype.card {y : S // g y=t} := by
    have eq := congrArg (Multiset.count t) mult
    change (univ.val.map f).count t = (univ.val.map g).count t at eq
    simp only [Multiset.count,Multiset.countP_map,← Finset.filter_val,Finset.card_val] at eq
    simpa [Fintype.card_subtype,Function.comp_def,eq_comm] using eq
  let parts t := Fintype.equivOfCardEq (counts t)
  exact ⟨Equiv.ofFiberEquiv parts, fun x => (Equiv.ofFiberEquiv_map parts x).symm⟩

#print axioms align_rich

end
end ThreeProblems.Core.SmallSource
