import DeckFork.SeventeenAnchorCells
import DeckFork.SeventeenAnchorOrbit
import DeckLocal.CoreBoundDiscrepancy
import Mathlib.Data.Nat.Digits.Defs

/-! Matching the entire multiset of signature populations of a repeated
anchor via a bounded radix code and Newton identities. -/

namespace DeckFork.SeventeenAnchor
open Finset DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {M : Type} [Fintype M] {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s]

def score (w : Tag M → ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) : ℕ :=
  ∑ x,w (signature r a x)

def powerTag (w : Tag M → ℕ) (j : ℕ) : Probe (M ⊕ Fin j) := fun E A =>
  (∏ i : Fin j,w (readTag Sum.inl (Sum.inr i) E A) : ℕ)

omit [Fintype M] in
theorem powerTag_value (w : Tag M → ℕ) (j : ℕ) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) : rooted r (powerTag w j) a=(score w r a ^ j : ℕ) := by
  let _ : DecidableEq (Fin j) := fun x y => Classical.propDecidable (x=y)
  unfold rooted
  change (∑ f : Fin j → Fin n,((∏ i,w (signature r a (f i)) : ℕ):ℤ))=_
  have h : ∑ f : Fin j → Fin n,∏ i,w (signature r a (f i))=score w r a^j := by
    convert! (Fintype.sum_pow (fun x => w (signature r a x)) j).symm using 2
    ext; simp
  exact_mod_cast h

theorem score_powers (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (w : Tag M → ℕ) (j : ℕ)
    (budget : Fintype.card M+j≤k) :
    ∑ a ∈ copies H r,score w r a^j=∑ b ∈ copies H s,score w s b^j := by
  have h := conditional_sum deck hk H (powerTag w j) (by simpa using budget)
  simp only [powerTag_value] at h
  exact_mod_cast h

/-- With c named copies, c spare slots determine the multiset of values of
any nonnegative weighted sum of the signature populations. -/
theorem score_multiset (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (w : Tag M → ℕ)
    (budget : Fintype.card M+(copies H r).card≤k) :
    (univ : Finset (copies H r)).val.map (fun a => score w r a.val)=
    (univ : Finset (copies H s)).val.map (fun b => score w s b.val) := by
  classical
  apply DeckLocal.CoreBound.multiset_eq_of_powers
  · simpa only [Fintype.card_coe] using copy_count_eq deck hk H (by omega)
  · intro j hj
    simp only [Fintype.card_coe] at hj
    rw [univ_eq_attach,univ_eq_attach,Finset.sum_attach (copies H r) (fun a => score w r a^j),
      Finset.sum_attach (copies H s) (fun b => score w s b^j)]
    exact score_powers deck hk H w j (by omega)

def digitsWeight (B : ℕ) (L : List (Tag M)) (t : Tag M) : ℕ :=
  Nat.ofDigits B (L.map fun v => if t=v then 1 else 0)

theorem digitsWeight_score (B : ℕ) (L : List (Tag M)) (r : Fin n → Fin n → Prop) [DecidableRel r]
    (a : M → Fin n) : score (digitsWeight B L) r a =
      Nat.ofDigits B (L.map (population r a)) := by
  classical
  induction L with
  | nil => simp [score,digitsWeight]
  | cons t L ih =>
    have pop : ∑ x : Fin n,(if signature r a x=t then (1:ℕ) else 0) = population r a t := by
      rw [←sum_filter]
      simp [population]
      congr 1
      ext x
      simp
    change (∑ x : Fin n,((if signature r a x=t then 1 else 0)+B*digitsWeight B L (signature r a x)))=_
    rw [sum_add_distrib,←mul_sum,pop]
    change population r a t + B*score (digitsWeight B L) r a=_
    rw [ih]
    rfl

omit [Fintype M] in
theorem population_le (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) (t : Tag M) :
    population r a t≤n := by
  unfold population
  exact (card_filter_le _ _).trans_eq (by simp)

theorem few_match (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool)
    (budget : Fintype.card M+(copies H r).card≤k) (a : M→Fin n) (ha : IsCopy H r a) :
    ∃ b,IsCopy H s b ∧ ∀ t,population r a t=population s b t := by
  classical
  let L := (univ : Finset (Tag M)).toList
  let w := digitsWeight (n+2) L
  have both := score_multiset deck hk H w budget
  have mem : score w r a∈(univ : Finset (copies H r)).val.map (fun z => score w r z.val) :=
    Multiset.mem_map.2 ⟨⟨a,mem_copies.2 ha⟩,mem_univ _,rfl⟩
  obtain ⟨b,_,eq⟩ := Multiset.mem_map.1 (both ▸ mem)
  refine ⟨b.val,mem_copies.1 b.property,?_⟩
  have codes := eq.symm
  change score (digitsWeight (n+2) L) r a = score (digitsWeight (n+2) L) s b.val at codes
  rw [digitsWeight_score,digitsWeight_score] at codes
  have bounded (q : Fin n → Fin n → Prop) [DecidableRel q] (z : M → Fin n) :
      ∀ x∈L.map (population q z),x<n+2 := by
    intro x hx
    obtain ⟨t,_,rfl⟩ := List.mem_map.1 hx
    have h := population_le q z t
    omega
  have eqn := Nat.ofDigits_inj_of_len_eq (by omega : 1<n+2) (by simp) (bounded r a) (bounded s b.val) codes
  exact fun t => List.map_inj_left.1 eqn t (by simp [L] : t∈L)

/-- In particular a six-point coherent root may occur three times in a
fifteen-point source with the ordinary nine-deck, and a five-point root may
occur four times. Their profiles may all differ. -/
theorem few_coherent_iso (deck : SameDeck r s k) (hk : k≤n) (H : M → M → Bool) (a : M→Fin n)
    (ha : IsCopy H r a) (budget : Fintype.card M+(copies H r).card≤k) (two : Fintype.card M+2≤k)
    (T : Tag M → Tag M → Bool) (rule : Coherent H r T) : Nonempty (r ≃r s) := by
  obtain ⟨b,hb,hist⟩ := few_match deck hk H budget a ha
  obtain ⟨e,_⟩ := iso_of_signatures a b T hist (rule a ha) (coherent_transfer deck hk H two T rule b hb)
  exact ⟨e⟩

#print axioms few_match
#print axioms few_coherent_iso
end
end DeckFork.SeventeenAnchor

