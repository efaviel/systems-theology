import DeckLocal.SeventeenCoverageMiddleDelete

/-! With two middle events, the first two moments determine the number of
labelled copies that avoid them. The incoming and outgoing degrees may differ
from each other, but are constant over the middle class. -/

namespace DeckLocal.SeventeenCoverage.Middle

open Finset DeckLocal.Overlaps DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {I A : Type} [Fintype I] [Fintype A]

def middles (r : A → A → Prop) : Finset A := univ.filter (BetweenSides r)

abbrev baseAll (r : A → A → Prop) (x y : {v : A // ¬BetweenSides r v}) : Prop := r x.val y.val

def Uniform (r : A → A → Prop) (d : Bool → ℕ) : Prop :=
  (∀ b,0<d b) ∧ ∀ x,BetweenSides r x → ∀ b,mass b r x=d b

private def hits (r : A → A → Prop) (a : I → A) := (univ.filter (fun i => BetweenSides r (a i))).card

private def witnessFlag (b : Bool) (i : I) (v : Tag I) : ℕ :=
  if (if b then (v i).2.2 else (v i).2.1) then 1 else 0

private def tally (d : Bool → ℕ) (dir : I → Bool) (v : Tag I) : ℕ :=
  ∑ i,d (!(dir i))*witnessFlag (dir i) i v

omit [Fintype I] in
private theorem flag_sum {r : A → A → Prop} [DecidableRel r] [DecidableEq A] (a : I → A) (i : I) (b : Bool) :
    (∑ y,witnessFlag b i (signature r a y))=mass b r (a i) := by
  cases b <;> simp [witnessFlag,signature,mass,sum_boole] <;>
    apply congrArg Finset.card <;> ext x <;> simp [side]

private theorem tally_sum {r : A → A → Prop} [DecidableRel r] [DecidableEq A] {d : Bool → ℕ}
    (same : Uniform r d) (H : I → I → Bool) (dir : I → Bool) (hit : ∀ i,seen (dir i) H i)
    {a : I → A} (ha : a∈copies H r) :
    (∑ y,tally d dir (signature r a y))=(d true*d false)*hits r a := by
  classical
  have val (i : I) : d (!(dir i))*mass (dir i) r (a i)=
      if BetweenSides r (a i) then d true*d false else 0 := by
    by_cases mid : BetweenSides r (a i)
    · rw [ite_eq_left mid,same.2 (a i) mid]
      cases dir i <;> simp [mul_comm]
    · rw [ite_eq_right mid]
      suffices h : mass (dir i) r (a i)=0 by simp [h]
      apply card_eq_zero.mpr
      apply filter_eq_empty_iff.mpr
      intro z _ zed
      obtain ⟨j,hj⟩ := hit i
      have cmp := (mem_copies.mp ha).2
      apply mid
      cases b : dir i with
      | true =>
        simp only [b,ite_true] at hj
        exact ⟨⟨z,by simpa [b,side] using zed⟩,⟨a j,of_decide_eq_true ((cmp i j).trans hj)⟩⟩
      | false =>
        simp only [b,Bool.false_eq_true,ite_false] at hj
        exact ⟨⟨a j,of_decide_eq_true ((cmp j i).trans hj)⟩,⟨z,by simpa [b,side] using zed⟩⟩
  unfold tally
  rw [sum_comm]
  simp only [←mul_sum,flag_sum,val]
  simp [hits,sum_ite,mul_comm]

private theorem cap_hits {r : A → A → Prop} {a : I → A} (inj : Function.Injective a) :
    hits r a≤(middles r).card := by
  classical
  let S := univ.filter fun i => BetweenSides r (a i)
  have sub : S.image a⊆middles r := by
    intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    exact mem_filter.mpr ⟨mem_univ _,(mem_filter.mp hi).2⟩
  simpa only [card_image_of_injective _ inj,S,hits] using card_le_card sub

private theorem avoided {r : A → A → Prop} [DecidableRel r] (H : I → I → Bool) :
    (copies H (baseAll r)).card=((copies H r).filter (fun a => hits r a=0)).card := by
  classical
  have zero (a : I → A) : hits r a=0 ↔ ∀ i,¬BetweenSides r (a i) := by
    simp [hits]
  apply card_bij (fun f _ => fun i => (f i).val)
  · intro f hf
    have good := mem_copies.mp hf
    exact mem_filter.mpr ⟨mem_copies.mpr ⟨Subtype.val_injective.comp good.1,good.2⟩,
      (zero _).mpr (fun i => (f i).property)⟩
  · intro f _ g _ eq
    exact funext fun i => Subtype.ext (congrFun eq i)
  · intro f hf
    obtain ⟨orig,avoid⟩ := mem_filter.mp hf
    let g (i : I) : {v : A // ¬BetweenSides r v} := ⟨f i,(zero f).mp avoid i⟩
    have good := mem_copies.mp orig
    exact ⟨g,mem_copies.mpr ⟨fun {i j} eq => good.1 (congrArg Subtype.val eq),good.2⟩,rfl⟩

private theorem inclusion_exclusion {r : A → A → Prop} [DecidableRel r] (H : I → I → Bool) (few : (middles r).card≤2) :
    2*(copies H (baseAll r)).card+3*(∑ a∈copies H r,hits r a)=
      2*(copies H r).card+∑ a∈copies H r,(hits r a)^2 := by
  have per (a : I → A) (ha : a∈copies H r) :
      2*(if hits r a=0 then 1 else 0)+3*hits r a=2+(hits r a)^2 := by
    have bound := (cap_hits (r:=r) (mem_copies.mp ha).1).trans few
    rcases (show hits r a=0 ∨ hits r a=1 ∨ hits r a=2 by omega) with z|z|z <;> simp [z]
  have sum := sum_congr rfl per
  rw [avoided H]
  simpa only [sum_add_distrib,←mul_sum,sum_boole,Nat.cast_id,sum_const,nsmul_eq_mul,mul_comm (b:=2)] using sum

theorem two_middle_active {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (cap : k≤n) {d : Bool → ℕ} (ur : Uniform r d) (us : Uniform s d)
    (fr : (middles r).card≤2) (fs : (middles s).card≤2)
    (H : I → I → Bool) (dir : I → Bool) (hit : ∀ i,seen (dir i) H i) (budget : Fintype.card I+2≤k) :
    (copies H (baseAll r)).card=(copies H (baseAll s)).card := by
  classical
  let c := d true*d false
  have pos : 0<c := Nat.mul_pos (ur.1 true) (ur.1 false)
  have first (q : Fin n → Fin n → Prop) [DecidableRel q] (uni : Uniform q d) :
      (∑ a∈copies H q,∑ x,tally d dir (signature q a x))=c*(∑ a∈copies H q,hits q a) := by
    rw [mul_sum]
    exact sum_congr rfl (fun a ha => tally_sum uni H dir hit ha)
  have second (q : Fin n → Fin n → Prop) [DecidableRel q] (uni : Uniform q d) :
      (∑ a∈copies H q,∑ x,∑ y,tally d dir (signature q a x)*tally d dir (signature q a y))=
        c^2*(∑ a∈copies H q,(hits q a)^2) := by
    rw [mul_sum]
    apply sum_congr rfl
    intro a ha
    simp only [←mul_sum,←sum_mul,tally_sum uni H dir hit ha,c,pow_two]
    ring
  have one := one_point_eq deck cap H (tally d dir) (by omega)
  rw [first r ur,first s us] at one
  have e1 := Nat.eq_of_mul_eq_mul_left pos one
  have two := two_point_eq deck cap H (fun x y _ => tally d dir x*tally d dir y) budget
  rw [second r ur,second s us] at two
  have e2 := Nat.eq_of_mul_eq_mul_left (pow_pos pos 2) two
  have total := copy_count_eq deck cap H (by omega : Fintype.card I≤k)
  have left := inclusion_exclusion H fr
  have right := inclusion_exclusion H fs
  omega

#print axioms two_middle_active

end
end DeckLocal.SeventeenCoverage.Middle

