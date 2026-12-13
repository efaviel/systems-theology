import Core.MarkedFactors
import Core.SmallSourceMoments

/-! A class of equal active row degrees may have arbitrarily many members.
The first two moments of its column incidences detect whether all of those
rows have identical outgoing neighborhoods. -/

namespace ThreeProblems.Core.RowClasses

open Finset DeckFork SmallSource
open DeckLocal.Separation (degreeCode)
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators Classical
noncomputable section

variable {n k : ℕ}
def palette (q : Fin n → Fin n → Prop) [DecidableRel q] := (active q).image (degreeCode q)
def rows (q : Fin n → Fin n → Prop) [DecidableRel q] (c : ℤ) := (active q).filter fun x => degreeCode q x=c
def columnCount (q : Fin n → Fin n → Prop) [DecidableRel q] (c : ℤ) (y : Fin n) :=
  ((rows q c).filter fun x => q x y).card

def uniform (q : Fin n → Fin n → Prop) [DecidableRel q] (c : ℤ) : Prop :=
  ∀ y, columnCount q c y=0 ∨ columnCount q c y=(rows q c).card

theorem bound (q : Fin n → Fin n → Prop) [DecidableRel q] (c : ℤ) (y : Fin n) :
    columnCount q c y ≤ (rows q c).card := card_le_card (filter_subset _ _)

def weight (q : Fin n → Fin n → Prop) [DecidableRel q] (D : Finset ℤ) (y : Fin n) : ℤ :=
  ∑ x, if q x y then ∏ c ∈ D, (degreeCode q x-c) else 0

private def coords {A B : Type} : (Option A → B) ≃ B × (A → B) where
  toFun f := (f none,fun i => f (some i))
  invFun p x := x.elim p.1 p.2
  left_inv f := by funext x; cases x <;> rfl
  right_inv _ := rfl

@[simp] private theorem co0 {A B : Type} (p : B × (A → B)) : coords.symm p none=p.1 := rfl
@[simp] private theorem co1 {A B : Type} (p : B × (A → B)) (i : A) : coords.symm p (some i)=p.2 i := rfl

private def edges (M : Type) : Probe (Option M) :=
  fun _ A => if ∀ i : M,A (some i) none=true then 1 else 0

private theorem unpack (q : Fin n → Fin n → Prop) [DecidableRel q] (D : Finset ℤ) (j : ℕ) :
    (∑ f : Option (Fin j) → Fin n, evalProbe q (edges (Fin j)) f *
      ∏ t : Fin j × ↥D,(degreeCode q (f (some t.1))-t.2.1)) = ∑ y, (weight q D y)^j := by
  classical
  let term (p : Fin n × (Fin j → Fin n)) := evalProbe q (edges (Fin j)) (coords.symm p) *
    ∏ t : Fin j × ↥D,(degreeCode q (p.2 t.1)-t.2.1)
  calc
    _ = ∑ p, term p := Fintype.sum_equiv coords _ term (fun _ => rfl)
    _ = _ := by
      rw [Fintype.sum_prod_type]
      apply sum_congr rfl
      intro y _
      let h (_ : Fin j) (x : Fin n) : ℤ := if q x y then ∏ c∈D,(degreeCode q x-c) else 0
      have point (a : Fin j → Fin n) : term (y,a) = ∏ i,h i (a i) := by
        simp only [term,edges,evalProbe,co0,co1,Fintype.prod_prod_type]
        split
        · rename_i yes
          have all (i : Fin j) : q (a i) y := of_decide_eq_true (yes i)
          rw [one_mul]
          apply prod_congr rfl
          intro i _
          simp only [h,ite_eq_left (all i)]
          rw [univ_eq_attach,prod_attach D (fun c => degreeCode q (a i)-c)]
        · rename_i no
          have fails : ¬∀ i,q (a i) y := fun all => no (fun i => decide_eq_true (all i))
          rw [zero_mul]
          obtain ⟨i,hi⟩ := not_forall.mp fails
          exact (prod_eq_zero (mem_univ i) (by simp [h,hi])).symm
      rw [sum_congr rfl (fun a _ => point a),← Fintype.prod_sum]
      simp [h,weight]

theorem powers {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k ≤ n) (D : Finset ℤ) (j : ℕ) (budget : 1+j+j*D.card≤k) :
    ∑ y,(weight r D y)^j = ∑ y,(weight s D y)^j := by
  rw [← unpack,← unpack]
  convert! MarkedFactors.transfer deck kn (edges (Fin j)) (fun p : Fin j × ↥D => some p.1)
    (fun p => p.2.1) (by simpa [add_comm] using budget) using 2 <;>
    exact congrArg (@Fintype.elems (Option (Fin j) → Fin n)) (Subsingleton.elim _ _)

private theorem value (q : Fin n → Fin n → Prop) [DecidableRel q] (c : ℤ) (y : Fin n) :
    weight q ((palette q).erase c) y =
      (∏ a ∈ (palette q).erase c,(c-a)) * columnCount q c y := by
  let D := (palette q).erase c
  let S := (rows q c).filter (fun x => q x y)
  let v := ∏ a ∈ D,(c-a)
  have entry (x : Fin n) : (if q x y then ∏ a ∈ D,(degreeCode q x-a) else 0) =
      if x∈S then v else 0 := by
    by_cases rel : q x y
    · have live := (active_iff _ _).2 ⟨y,rel⟩
      by_cases label : degreeCode q x=c
      · simp [S,rows,v,rel,live,label]
      · have has : degreeCode q x∈D := mem_erase.mpr ⟨label,mem_image_of_mem _ live⟩
        have z : (∏ a∈D,(degreeCode q x-a))=0 := prod_eq_zero has (sub_self _)
        simp [S,rows,rel,label,z]
    · simp [S,rel]
  change (∑ x, if q x y then ∏ a∈D,(degreeCode q x-a) else 0) = v*S.card
  rw [sum_congr rfl (fun x _ => entry x),← sum_filter]
  simp [mul_comm]

theorem same_palette {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (degree : degreeProfile r=degreeProfile s) :
    palette r = palette s ∧ ∀ c,(rows r c).card=(rows s c).card := by
  classical
  obtain ⟨e,L⟩ := DeckLocal.Separation.degree_alignment r s degree
  have label x : degreeCode s (e x)=degreeCode r x := by simp [degreeCode,(L x).1,(L x).2]
  have mapped (x : Fin n) : e x∈active s ↔ x∈active r := by simp [active,(L x).1]
  constructor
  · ext c
    constructor
    · rintro hc
      obtain ⟨x,hx,rfl⟩ := mem_image.mp hc
      exact mem_image.mpr ⟨e x,(mapped x).2 hx,label x⟩
    · rintro hc
      obtain ⟨z,hz,rfl⟩ := mem_image.mp hc
      obtain ⟨x,rfl⟩ := e.surjective z
      exact mem_image.mpr ⟨x,(mapped x).1 hz,(label x).symm⟩
  · intro c
    apply card_bij (fun x _ => e x)
    · exact fun x hx => by simpa only [rows,mem_filter,mapped,label] using hx
    · exact fun _ _ _ _ eq => e.injective eq
    · intro y hy
      obtain ⟨x,rfl⟩ := e.surjective y
      exact ⟨x,by simpa only [rows,mem_filter,mapped,label] using hy,rfl⟩

/-- At card budget 2d+1 an arbitrary mate of a relation inherits every
uniform class of a palette of d active joint-degree labels. -/
theorem uniform_transfer {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (kn : k ≤ n) (degree : degreeProfile r=degreeProfile s)
    (c : ℤ) (member : c∈palette r) (budget : 2*(palette r).card+1 ≤ k)
    (all : uniform r c) : uniform s c := by
  classical
  obtain ⟨pal,sizes⟩ := same_palette degree
  let D := (palette r).erase c
  let w : ℤ := ∏ a∈D,(c-a)
  have nz : w≠0 := prod_ne_zero_iff.mpr (fun a ha => sub_ne_zero.mpr (mem_erase.mp ha).1.symm)
  have cd : D.card+1=(palette r).card := card_erase_add_one member
  have moments (j : ℕ) (cap : 1+j+j*D.card≤k) :
      (∑ y, (columnCount r c y:ℤ)^j) = ∑ y, (columnCount s c y:ℤ)^j := by
    have h := powers deck kn D j cap
    have a (y : Fin n) : weight r D y=w*columnCount r c y := value r c y
    have b (y : Fin n) : weight s D y=w*columnCount s c y := by simpa [w,D,pal] using value s c y
    simp only [a,b,mul_pow,←Finset.mul_sum] at h
    exact mul_left_cancel₀ (pow_ne_zero j nz) h
  have h1 := moments 1 (by omega)
  have h2 := moments 2 (by omega)
  simp only [pow_one] at h1
  let m : ℤ := (rows r c).card
  have first (y : Fin n) : (columnCount r c y:ℤ)*(m-columnCount r c y)=0 := by
    rcases all y with h|h <;> simp [m,h]
  have expand (v : Fin n → ℕ) :
      (∑ y, (v y:ℤ)*(m-v y)) = m*(∑ y,(v y:ℤ))-∑ y,(v y:ℤ)^2 := by
    simp only [Finset.mul_sum,←Finset.sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  have empty : (∑ y,(columnCount s c y:ℤ)*(m-columnCount s c y))=0 := by
    rw [expand,←h1,←h2,←expand,sum_congr rfl (fun y _ => first y),sum_const_zero]
  intro y
  have pos (a : Fin n) (_ : a∈(univ : Finset (Fin n))) :
      0≤(columnCount s c a:ℤ)*(m-columnCount s c a) := by
    have b := bound s c a
    have mm := sizes c
    have le : columnCount s c a ≤ (rows r c).card := by omega
    exact mul_nonneg (by positivity) (sub_nonneg.mpr (by dsimp [m]; exact_mod_cast le))
  have e := (sum_eq_zero_iff_of_nonneg pos).mp empty y (mem_univ _)
  rcases mul_eq_zero.mp e with z|z
  · exact Or.inl (by exact_mod_cast z)
  · have h : ((rows r c).card:ℤ)=(columnCount s c y:ℤ) := sub_eq_zero.mp z
    have a : columnCount s c y=(rows r c).card := by exact_mod_cast h.symm
    exact Or.inr (a.trans (sizes c))

#print axioms powers
#print axioms uniform_transfer

end
end ThreeProblems.Core.RowClasses
