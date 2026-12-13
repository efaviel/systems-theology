import DeckFork.SeventeenAnchorOrbit

/-! A basis of integral vertex indicators around a repeated directed anchor.
Pair tests transport the entire relative labelled order to an arbitrary mate. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
variable {M V : Type} [Fintype M] [Fintype V]

def disagree (r : Fin n → Fin n → Prop) [DecidableRel r] (eqv edge : Bool) (x y : Fin n) : ℤ :=
  if decide (x=y)=eqv ∧ decide (r x y)=edge then 0 else 1

def disagreementTest {M : Type} (eqv edge : Bool) : Probe (M ⊕ (Unit ⊕ Unit)) := fun E A =>
  let u := Sum.inr (Sum.inl ())
  let v := Sum.inr (Sum.inr ())
  if E u v=eqv ∧ A u v=edge then 0 else 1

def pairProbe {M V : Type} (eqv edge : Bool) (P Q : Probe ((M ⊕ Unit) ⊕ V)) :
    Probe (M ⊕ ((Unit ⊕ Unit) ⊕ (V ⊕ V))) :=
  nest (gate (disagreementTest eqv edge)
    (glue (focus (Sum.map id Sum.inl) P) (focus (Sum.map id Sum.inr) Q)))

local instance (priority := 1100) : DecidableEq (Unit ⊕ Unit) := fun x y => Classical.propDecidable (x=y)

theorem two_vertex_sum (F : (Unit ⊕ Unit → Fin n) → ℤ) :
    ∑ z,F z = ∑ x : Fin n, ∑ y : Fin n,F (Sum.elim (fun _ => x) (fun _ => y)) := by
  let e := (Equiv.sumArrowEquivProdArrow Unit Unit (Fin n)).trans
    ((Equiv.funUnique Unit (Fin n)).prodCongr (Equiv.funUnique Unit (Fin n)))
  calc
    _ = ∑ p : Fin n × Fin n,F (Sum.elim (fun _ => p.1) (fun _ => p.2)) := by
      apply Fintype.sum_equiv e _ _
      intro z
      congr 1
      funext i
      rcases i with ⟨⟩|⟨⟩ <;> rfl
    _ = _ := Fintype.sum_prod_type _

omit [Fintype M] in
theorem pairProbe_at (r : Fin n → Fin n → Prop) [DecidableRel r] (eqv edge : Bool)
    (P Q : Probe ((M ⊕ Unit) ⊕ V)) (a : M → Fin n) {v w : Fin n}
    (hp : ∀ x,value r P a x=if x=v then 1 else 0)
    (hq : ∀ y,value r Q a y=if y=w then 1 else 0) :
    rooted r (pairProbe eqv edge P Q) a=disagree r eqv edge v w := by
  unfold pairProbe
  rw [rooted_nest,two_vertex_sum]
  simp only [rooted_gate,rooted_glue,rooted_focus]
  have pair (x y : Fin n) :
      (Sum.elim a (Sum.elim (fun _ : Unit => x) (fun _ : Unit => y))) ∘ Sum.map id Sum.inl =
      Sum.elim a (fun _ : Unit => x) ∧
      (Sum.elim a (Sum.elim (fun _ : Unit => x) (fun _ : Unit => y))) ∘ Sum.map id Sum.inr =
      Sum.elim a (fun _ : Unit => y) := by
    constructor <;> funext i <;> cases i <;> rfl
  simp only [(pair _ _).1,(pair _ _).2]
  change (∑ x : Fin n,∑ y : Fin n,disagree r eqv edge x y *
    (value r P a x*value r Q a y))=_
  simp only [hp,hq,mul_ite,mul_one,mul_zero]
  simp

/-- All requirements concern only the source. At each occurrence of the
root pattern the probe names may change by an automorphism. -/
theorem basis_iso (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool)
    (present : ∃ a,IsCopy H r a) (F : Fin n → Probe ((M ⊕ Unit) ⊕ V))
    (basis : ∀ a,IsCopy H r a → ∃ e : r ≃r r,
      ∀ i x,value r (F i) a x = if x=e i then 1 else 0)
    (budget : Fintype.card M+2*(1+Fintype.card V)≤k) : Nonempty (r ≃r s) := by
  classical
  have found : (copies H s).Nonempty := by
    obtain ⟨a,ha⟩ := present
    rw [←card_pos,←copy_count_eq deck hk H (by omega)]
    exact card_pos.2 ⟨a,mem_copies.2 ha⟩
  obtain ⟨b,hb⟩ := found
  have pins (a) (ha : IsCopy H s a) (i : Fin n) :
      ∃ v,∀ x,value s (F i) a x=if x=v then 1 else 0 := by
    apply conditional_point deck hk H (F i) _ budget a ha
    intro z hz
    obtain ⟨e,he⟩ := basis z hz
    exact ⟨e i,he i⟩
  choose f hf using pins b (mem_copies.1 hb)
  have correct (i j : Fin n) :
      decide (f i=f j)=decide (i=j) ∧ decide (s (f i) (f j))=decide (r i j) := by
    let D := pairProbe (decide (i=j)) (decide (r i j)) (F i) (F j)
    have source : ∑ a ∈ copies H r,rooted r D a=0 := by
      apply sum_eq_zero
      intro a ha
      obtain ⟨e,he⟩ := basis a (mem_copies.1 ha)
      rw [show rooted r D a = _ from pairProbe_at r _ _ _ _ a (he i) (he j)]
      simp [disagree,e.injective.eq_iff,e.map_rel_iff]
    have both := conditional_sum deck hk H D (by
      simp only [Fintype.card_sum,Fintype.card_unit]; omega)
    have nonneg (a) (ha : a∈copies H s) : 0≤rooted s D a := by
      obtain ⟨v,hv⟩ := pins a (mem_copies.1 ha) i
      obtain ⟨w,hw⟩ := pins a (mem_copies.1 ha) j
      rw [show rooted s D a = _ from pairProbe_at s _ _ _ _ a hv hw]
      unfold disagree
      split <;> decide
    have zero := (sum_eq_zero_iff_of_nonneg nonneg).1 (both.symm.trans source) b hb
    rw [show rooted s D b = _ from pairProbe_at s _ _ _ _ b (hf i) (hf j)] at zero
    simpa [disagree] using zero
  have inj : Function.Injective f := fun {i j} h => (decide_eq_decide.1 (correct i j).1).1 h
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).1 inj)
  exact ⟨{toEquiv := e, map_rel_iff' := fun {i j} => decide_eq_decide.1 (correct i j).2}⟩

omit [Fintype M] in
theorem rooted_iso (e : r ≃r s) (P : Probe (M ⊕ V)) (a : M → Fin n) :
    rooted s P (e ∘ a) = rooted r P a := by
  unfold rooted
  apply Fintype.sum_equiv (Equiv.arrowCongr (Equiv.refl V) e.symm.toEquiv) _ _
  intro z
  have paired (i : M ⊕ V) : Sum.elim (e ∘ a) z i =
      e (Sum.elim a ((Equiv.arrowCongr (Equiv.refl V) e.symm.toEquiv) z) i) := by
    cases i <;> simp
  unfold evalProbe
  congr 1
  · funext i j
    simp only [paired,e.injective.eq_iff]
  · funext i j
    simp only [paired,e.map_rel_iff]

omit [Fintype M] in
theorem value_iso (e : r ≃r s) (P : Probe ((M ⊕ Unit) ⊕ V)) (a : M → Fin n) (x : Fin n) :
    value s P (e ∘ a) (e x)=value r P a x := by
  have h : Sum.elim (e ∘ a) (fun _ : Unit => e x) = e ∘ Sum.elim a (fun _ : Unit => x) := by
    funext i; cases i <;> rfl
  unfold value
  rw [h,rooted_iso]

/-- It suffices to check the indicator matrix at one root when all its
named copies form one orbit. -/
theorem orbit_basis_iso (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (a : M → Fin n)
    (ha : IsCopy H r a) (orbit : ∀ z,IsCopy H r z → ∃ e : r ≃r r,z=e ∘ a)
    (F : Fin n → Probe ((M ⊕ Unit) ⊕ V))
    (delta : ∀ i x,value r (F i) a x=if x=i then 1 else 0)
    (budget : Fintype.card M+2*(1+Fintype.card V)≤k) : Nonempty (r ≃r s) := by
  apply basis_iso deck hk H ⟨a,ha⟩ F _ budget
  intro z hz
  obtain ⟨e,rfl⟩ := orbit z hz
  refine ⟨e,fun i x => ?_⟩
  obtain ⟨y,rfl⟩ := e.surjective x
  rw [value_iso,delta]
  simp only [e.injective.eq_iff]

#print axioms basis_iso
#print axioms orbit_basis_iso
end
end DeckFork.SeventeenAnchor

