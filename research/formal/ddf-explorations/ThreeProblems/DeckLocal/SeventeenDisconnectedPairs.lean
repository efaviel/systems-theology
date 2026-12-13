import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Card
import Mathlib.Tactic

/-! Pairing points of different types yields a cover by at most d singleton
or two-point sets when no type contains more than d points. -/

namespace DeckLocal.Seventeen

open Finset

variable {A K : Type} [DecidableEq A] [DecidableEq K]

def group (S : Finset A) (f : A → K) (c : K) := S.filter (fun x => f x=c)

private theorem three_groups (S : Finset A) (f : A → K) {a b c : K} (ab : a≠b) (ac : a≠c) (bc : b≠c) :
    (group S f a).card+(group S f b).card+(group S f c).card≤S.card := by
  have dis {i j : K} (h : i≠j) : Disjoint (group S f i) (group S f j) := by
    apply disjoint_left.mpr
    intro x hi hj
    exact h ((mem_filter.mp hi).2.symm.trans (mem_filter.mp hj).2)
  rw [← card_union_of_disjoint (dis ab),← card_union_of_disjoint (disjoint_union_left.mpr ⟨dis ac,dis bc⟩)]
  exact card_le_card (union_subset (union_subset (filter_subset ..) (filter_subset ..)) (filter_subset ..))

private theorem pick_groups (S : Finset A) (f : A → K) (d : ℕ)
    (many : d+1<S.card) (total : S.card≤2*(d+1))
    (bound : ∀ c,(group S f c).card≤d+1) :
    ∃ x∈S,∃ y∈S,f x≠f y ∧ ∀ c,(group ((S.erase x).erase y) f c).card≤d := by
  classical
  obtain ⟨x,hx,mx⟩ := S.exists_max_image (fun i => (group S f (f i)).card)
    (card_pos.mp (by omega))
  let T := S.filter fun i => f i ≠ f x
  have ne : T.Nonempty := by
    by_contra! empty
    have ss : S⊆group S f (f x) := by
      intro z hz
      apply mem_filter.mpr
      refine ⟨hz,?_⟩
      by_contra h
      have m : z∈T := mem_filter.mpr ⟨hz,h⟩
      simp [empty] at m
    have := (card_le_card ss).trans (bound _)
    omega
  obtain ⟨y,hy,my⟩ := T.exists_max_image (fun i => (group S f (f i)).card) ne
  obtain ⟨ym,ny⟩ := mem_filter.mp hy
  refine ⟨x,hx,y,ym,ny.symm,?_⟩
  let R := (S.erase x).erase y
  have sub (c) : group R f c ⊆ group S f c := by
    intro z hz
    exact mem_filter.mpr ⟨(mem_erase.mp (mem_erase.mp (mem_filter.mp hz).1).2).2,(mem_filter.mp hz).2⟩
  intro c
  change (group R f c).card≤d
  by_cases cx : c=f x
  · subst c
    have strict : group R f (f x) ⊂ group S f (f x) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub _,fun e => by
        have hit : x∈group R f (f x) := e ▸ mem_filter.mpr ⟨hx,rfl⟩
        simp [group,R] at hit⟩
    have := card_lt_card strict
    have := bound (f x)
    omega
  by_cases cy : c=f y
  · subst c
    have strict : group R f (f y) ⊂ group S f (f y) :=
      Finset.ssubset_iff_subset_ne.mpr ⟨sub _,fun e => by
        have hit : y∈group R f (f y) := e ▸ mem_filter.mpr ⟨ym,rfl⟩
        simp [group,R] at hit⟩
    have := card_lt_card strict
    have := bound (f y)
    omega
  have small : (group S f c).card≤d := by
    by_contra! large
    obtain ⟨z,hz⟩ := card_pos.mp (show 0<(group S f c).card by omega)
    obtain ⟨zs,zc⟩ := mem_filter.mp hz
    have zt : z∈T := mem_filter.mpr ⟨zs,zc ▸ cx⟩
    have xa := mx z zs
    have ya := my z zt
    rw [zc] at xa ya
    have := three_groups S f ny.symm (Ne.symm cx) (Ne.symm cy)
    omega
  exact (card_le_card (sub _)).trans small

/-- Each selected test may kill two points from different groups. The
construction uses at most d tests and only the two indicated cardinal bounds. -/
theorem pair_cover {F : Type} (S : Finset A) (f : A → K) (works : F → A → Prop)
    (good : F → Prop) (one : ∀ x∈S,∃ z,good z ∧ works z x)
    (two : ∀ x∈S,∀ y∈S,f x≠f y → ∃ z,good z ∧ works z x ∧ works z y)
    (d : ℕ) (total : S.card≤2*d) (bound : ∀ c,(group S f c).card≤d) :
    ∃ L : List F,L.length≤d ∧ (∀ z∈L,good z) ∧ ∀ x∈S,∃ z∈L,works z x := by
  classical
  induction d generalizing S with
  | zero =>
    have zero : S=∅ := card_eq_zero.mp (by omega)
    exact ⟨[],by simp,by simp,by simp [zero]⟩
  | succ d ih =>
    by_cases few : S.card≤d+1
    · choose z zg zw using fun x : S => one x.1 x.2
      let L := S.attach.toList.map z
      refine ⟨L,by simpa [L] using few,?_,?_⟩
      · intro t ht
        obtain ⟨j,_,rfl⟩ := List.mem_map.mp ht
        exact zg j
      · intro x hx
        exact ⟨z ⟨x,hx⟩,List.mem_map.mpr ⟨⟨x,hx⟩,by simp,rfl⟩,zw _⟩
    obtain ⟨x,hx,y,hy,neq,sm⟩ := pick_groups S f d (by omega) total bound
    let R := (S.erase x).erase y
    have xy : x≠y := fun eq => neq (congrArg f eq)
    have sub : R⊆S := (erase_subset ..).trans (erase_subset ..)
    have size : R.card≤2*d := by
      have ym : y∈S.erase x := mem_erase.mpr ⟨xy.symm,hy⟩
      have ca := card_erase_add_one hx
      have cb := card_erase_add_one ym
      dsimp [R]
      omega
    obtain ⟨t,ok,tx,ty⟩ := two x hx y hy neq
    obtain ⟨L,le,valid,all⟩ := ih R (fun w h => one w (sub h))
      (fun z hz w hw => two z (sub hz) w (sub hw)) size sm
    refine ⟨t::L,by simpa using le,by simpa using And.intro ok valid,?_⟩
    intro w hw
    by_cases wx : w=x
    · exact ⟨t,by simp,wx ▸ tx⟩
    by_cases wy : w=y
    · exact ⟨t,by simp,wy ▸ ty⟩
    obtain ⟨z,hz,hit⟩ := all w (mem_erase.mpr ⟨wy,mem_erase.mpr ⟨wx,hw⟩⟩)
    exact ⟨z,List.mem_cons_of_mem _ hz,hit⟩

#print axioms pair_cover

end DeckLocal.Seventeen
