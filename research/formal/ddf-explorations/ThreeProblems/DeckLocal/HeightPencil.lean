import DeckLocal.HeightLines

/-! Given any distinguished degree point, pair the other degree points
from distinct projective directions. The number of factors is controlled
by the largest direction class and half the number of points. -/

namespace DeckLocal.Height

open Finset

def direction (p a : Degree) : Option ℚ :=
  if a.1=p.1 then none else some (((a.2:ℚ)-p.2)/((a.1:ℚ)-p.1))

theorem noncollinear_of_directions {p a b : Degree} (pa : p≠a) (pb : p≠b)
    (apart : direction p a≠direction p b) : (joiningLine a b).atPoint p≠0 := by
  intro zero
  apply apart
  have det : ((a.1:ℚ)-p.1)*((b.2:ℚ)-p.2) = ((b.1:ℚ)-p.1)*((a.2:ℚ)-p.2) := by
    have z : ((a.1:ℤ)-p.1)*((b.2:ℤ)-p.2) = ((b.1:ℤ)-p.1)*((a.2:ℤ)-p.2) := by
      dsimp [DegreeLine.atPoint,joiningLine] at zero
      linear_combination zero
    exact_mod_cast z
  by_cases ax : a.1=p.1
  · have ay : ((a.2:ℚ)-p.2)≠0 := sub_ne_zero.mpr (by exact_mod_cast
        (fun h => pa (Prod.ext ax h).symm : a.2≠p.2))
    rw [ax,sub_self,zero_mul,eq_comm,mul_eq_zero] at det
    have bx : b.1=p.1 := by exact_mod_cast sub_eq_zero.mp (det.resolve_right ay)
    simp [direction,ax,bx]
  by_cases bx : b.1=p.1
  · have by' : ((b.2:ℚ)-p.2)≠0 := sub_ne_zero.mpr (by exact_mod_cast
        (fun h => pb (Prod.ext bx h).symm : b.2≠p.2))
    rw [bx,sub_self,zero_mul,mul_eq_zero] at det
    have ax' : a.1=p.1 := by exact_mod_cast sub_eq_zero.mp (det.resolve_right by')
    exact (ax ax').elim
  simp only [direction,ax,bx,ite_false,Option.some.injEq]
  apply (div_eq_div_iff (sub_ne_zero.mpr (by exact_mod_cast ax)) (sub_ne_zero.mpr (by exact_mod_cast bx))).mpr
  linear_combination -det

private def group {α κ : Type*} [DecidableEq κ] (T : Finset α) (f : α → κ) (a : α) :=
  T.filter fun x => f x=f a

private theorem three_groups {α κ : Type*} [DecidableEq α] [DecidableEq κ]
    (T : Finset α) (f : α → κ) {a b z : α} (ab : f a≠f b) (az : f a≠f z) (bz : f b≠f z) :
    (group T f a).card+(group T f b).card+(group T f z).card≤T.card := by
  have dis {u v : α} (h : f u≠f v) : Disjoint (group T f u) (group T f v) :=
    disjoint_left.mpr (fun x xu xv => h ((mem_filter.mp xu).2.symm.trans (mem_filter.mp xv).2))
  have inc : ((group T f a∪group T f b)∪group T f z) ⊆ T :=
    union_subset (union_subset (filter_subset _ _) (filter_subset _ _)) (filter_subset _ _)
  have count := card_le_card inc
  rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨dis az,dis bz⟩),card_union_of_disjoint (dis ab)] at count
  exact count

private theorem single_factors (T : Finset Degree) (p : Degree) (np : p∉T) :
    ∃ F : List DegreeLine,F.length=T.card ∧ (∀ f∈F,f.atPoint p≠0) ∧ ∀ z∈T,∃ f∈F,f.atPoint z=0 := by
  classical
  have single (x : ↥T) : ∃ l : DegreeLine,l.atPoint p≠0 ∧ l.atPoint x.1=0 := by
    have ne : p≠x.1 := fun h => np (h ▸ x.2)
    by_cases ax : p.1=x.val.1
    · have ay : p.2≠x.val.2 := fun h => ne (Prod.ext ax h)
      exact ⟨⟨-(x.val.2:ℤ),0,1⟩,by simp [DegreeLine.atPoint]; omega,by simp [DegreeLine.atPoint]⟩
    · exact ⟨⟨-(x.val.1:ℤ),1,0⟩,by simp [DegreeLine.atPoint]; omega,by simp [DegreeLine.atPoint]⟩
  choose L nonzero zero using single
  refine ⟨T.attach.toList.map L,by simp,?_,?_⟩
  · intro l hl
    obtain ⟨x,_,rfl⟩ := List.mem_map.mp hl
    exact nonzero x
  · intro x hx
    let v : ↥T := ⟨x,hx⟩
    exact ⟨L v,List.mem_map.mpr ⟨v,by simp,rfl⟩,zero v⟩

def pencilLoad (T : Finset Degree) (p a : Degree) : ℕ := (T.filter fun x => direction p x=direction p a).card

/-- m affine factors suffice if at most 2m points are to be removed and no
line through the distinguished point contains more than m of those points. -/
theorem pencil_cover (p : Degree) (T : Finset Degree) (m : ℕ) (np : p∉T) (total : T.card≤2*m)
    (balanced : ∀ z∈T,pencilLoad T p z ≤ m) : ∃ F : List DegreeLine,F.length ≤ m ∧
      (∀ f∈F,f.atPoint p≠0) ∧ ∀ z∈T,∃ f∈F,f.atPoint z=0 := by
  classical
  induction m generalizing T with
  | zero =>
    have empty : T=∅ := card_eq_zero.mp (by omega)
    subst T
    exact ⟨[],by decide,by simp,by simp⟩
  | succ m ih =>
    by_cases few : T.card ≤ m+1
    · obtain ⟨F,size,works⟩ := single_factors T p np
      exact ⟨F,size ▸ few,works⟩
    have nt : T.Nonempty := card_pos.mp (by omega)
    let f := direction p
    let g := fun z => (group T f z).card
    obtain ⟨a,ha,largest⟩ := T.exists_max_image g nt
    let V := T.filter (fun x => f x≠f a)
    have nv : V.Nonempty := by
      by_contra no
      have incl : T⊆group T f a := by
        intro x hx
        apply mem_filter.mpr
        exact ⟨hx,by by_contra neq; exact no ⟨x,mem_filter.mpr ⟨hx,neq⟩⟩⟩
      have z := card_le_card incl
      have y : (group T f a).card ≤ m+1 := balanced a ha
      omega
    obtain ⟨b,bv,second⟩ := V.exists_max_image g nv
    obtain ⟨hb,ba⟩ := mem_filter.mp bv
    have ne : b≠a := fun h => ba (congrArg f h)
    let R := (T.erase a).erase b
    have inc : R⊆T := (erase_subset _ _).trans (erase_subset _ _)
    have alive : b∈T.erase a := mem_erase.mpr ⟨ne,hb⟩
    have sub (z : Degree) : group R f z⊆group T f z := filter_subset_filter _ inc
    have old (z : Degree) (hz : z∈T) : (group T f z).card ≤ m+1 := balanced z hz
    have shrink (z x : Degree) (hx : x∈T) (gone : x∉R) (eqn : f x=f z) :
        (group R f z).card<(group T f z).card := by
      apply card_lt_card
      apply ssubset_iff_subset_ne.mpr
      refine ⟨sub z,?_⟩
      intro eqn'
      have hit : x∈group T f z := mem_filter.mpr ⟨hx,eqn⟩
      rw [← eqn'] at hit
      exact gone (mem_filter.mp hit).1
    have reduced (z : Degree) (hz : z∈R) : pencilLoad R p z ≤ m := by
      change (group R f z).card ≤ m
      have cap := old z (inc hz)
      by_cases za : f z=f a
      · have sm := shrink z a ha (by simp [R]) za.symm
        omega
      by_cases zb : f z=f b
      · have sm := shrink z b hb (by simp [R]) zb.symm
        omega
      have inV : z∈V := mem_filter.mpr ⟨inc hz,za⟩
      have l : (group T f z).card≤(group T f a).card := largest z (inc hz)
      have s : (group T f z).card≤(group T f b).card := second z inV
      have separate := three_groups T f (Ne.symm ba) (Ne.symm za) (Ne.symm zb)
      have count := card_le_card (sub z)
      omega
    have sizes : R.card+2=T.card := by
      have s := card_erase_add_one alive
      have t := card_erase_add_one ha
      dsimp [R]
      omega
    obtain ⟨F,sz,keep,cover⟩ := ih R (fun h => np (inc h)) (by omega) reduced
    let l := joiningLine a b
    have positive := noncollinear_of_directions (p:=p) (a:=a) (b:=b) (fun e => np (e ▸ ha)) (fun e => np (e ▸ hb)) (Ne.symm ba)
    have first : l.atPoint a=0 := by dsimp [l,joiningLine,DegreeLine.atPoint]; ring
    have last : l.atPoint b=0 := by dsimp [l,joiningLine,DegreeLine.atPoint]; ring
    refine ⟨l::F,by simp; omega,?_,?_⟩
    · intro v hv
      exact (List.mem_cons.mp hv).elim (fun eq => eq ▸ positive) (keep v)
    · intro x hx
      by_cases xa : x=a
      · exact ⟨l,List.mem_cons_self,xa ▸ first⟩
      by_cases xb : x=b
      · exact ⟨l,List.mem_cons_self,xb ▸ last⟩
      obtain ⟨v,hv,zero⟩ := cover x (mem_erase.mpr ⟨xb,mem_erase.mpr ⟨xa,hx⟩⟩)
      exact ⟨v,List.mem_cons_of_mem _ hv,zero⟩

#print axioms pencil_cover

end DeckLocal.Height

