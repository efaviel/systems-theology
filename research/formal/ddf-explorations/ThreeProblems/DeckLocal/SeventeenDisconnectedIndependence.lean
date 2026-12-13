import DeckLocal.SeventeenDisconnectedRaw
import Mathlib.Algebra.BigOperators.Group.Finset.Powerset
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! The value of an antichain polynomial on a small vertex cover. -/

namespace DeckLocal.Seventeen

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {A : Type} [DecidableEq A]

abbrev AntiSet {I : Type} (r : I → I → Prop) (s : Finset I) :=
  DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain r s

def independence (r : A → A → Prop) [DecidableRel r] (U : Finset A) (z : ℚ) :=
  ∑ s∈U.powerset,if AntiSet r s then z^s.card else 0

def available (r : A → A → Prop) [DecidableRel r] (v : A) (U : Finset A) :=
  U.filter fun x => ¬r v x ∧ ¬r x v

omit [DecidableEq A] in
theorem anti_hereditary {r : A → A → Prop} {S T : Finset A} (h : AntiSet r S) (sub : T⊆S) : AntiSet r T :=
  fun i hi j hj => h i (sub hi) j (sub hj)

theorem anti_insert_iff (P : CausalSet A) [DecidableRel P.before] {U s : Finset A} (v : A) (sub : s⊆U) :
    AntiSet P.before (insert v s) ↔ s⊆available P.before v U ∧ AntiSet P.before s := by
  constructor
  · intro h
    refine ⟨?_,anti_hereditary h (subset_insert ..)⟩
    intro x hx
    exact mem_filter.mpr ⟨sub hx,h v (mem_insert_self ..) x (mem_insert_of_mem hx),h x (mem_insert_of_mem hx) v (mem_insert_self ..)⟩
  · rintro ⟨av,h⟩ x hx y hy
    rcases mem_insert.mp hx with rfl|xv <;> rcases mem_insert.mp hy with rfl|yv
    · exact P.irrefl _
    · exact (mem_filter.mp (av yv)).2.1
    · exact (mem_filter.mp (av xv)).2.2
    · exact h _ xv _ yv

theorem independence_insert (P : CausalSet A) [DecidableRel P.before] (U : Finset A) (v : A) (new : v∉U) (z : ℚ) :
    independence P.before (insert v U) z=independence P.before U z+z*independence P.before (available P.before v U) z := by
  let V := available P.before v U
  have subsets : V.powerset=U.powerset.filter (fun s => s⊆V) := by
    ext s
    simp only [mem_powerset,mem_filter]
    exact ⟨fun h => ⟨h.trans (filter_subset ..),h⟩,And.right⟩
  simp only [independence,sum_powerset_insert new]
  apply congrArg (_+·)
  change _=z*∑ s∈V.powerset,_
  rw [subsets,sum_filter,mul_sum]
  apply sum_congr rfl
  intro s hs
  have sub := mem_powerset.mp hs
  have small := card_insert_of_notMem (fun h => new (sub h))
  have test : AntiSet P.before (insert v s) ↔ s⊆V ∧ AntiSet P.before s := anti_insert_iff P v sub
  by_cases cov : s⊆V <;> by_cases ok : AntiSet P.before s <;>
    simp [test,cov,ok,small,pow_succ,mul_comm]

theorem independence_antichain {r : A → A → Prop} [DecidableRel r] (U : Finset A)
    (anti : AntiSet r U) (z : ℚ) : independence r U z=(1+z)^U.card := by
  have w : independence r U z=∑ s∈U.powerset,z^s.card :=
    sum_congr rfl fun s hs => by simp [anti_hereditary anti (mem_powerset.mp hs)]
  rw [w]
  simpa [add_comm] using (Finset.prod_add (fun _ : A => z) (fun _ => (1:ℚ)) U).symm

private def errors : ℕ → ℚ × ℚ
  | 0 => (0,0)
  | j+1 => let p := errors j; (p.1+(1+p.2)/2,p.2+p.1/2)

private theorem errors_pos (j : ℕ) : 0≤(errors j).1 ∧ 0≤(errors j).2 := by
  induction j with
  | zero => norm_num [errors]
  | succ j ih => dsimp [errors]; constructor <;> linarith [ih.1,ih.2]

private theorem cover_bounds (P : CausalSet A) [DecidableRel P.before] (j : ℕ) (U V : Finset A)
    (dis : Disjoint U V) (anti : AntiSet P.before U) (budget : V.card≤j) :
    -(errors j).1 ≤ independence P.before (U∪V) (-(1/2)) ∧
    independence P.before (U∪V) (-(1/2))≤(1/2:ℚ)^U.card+(errors j).2 := by
  induction j generalizing U V with
  | zero =>
    have empty := card_eq_zero.mp (by omega : V.card=0)
    rw [empty,union_empty,independence_antichain U anti]
    norm_num [errors]
  | succ j ih =>
    by_cases empty : V=∅
    · rw [empty,union_empty,independence_antichain U anti]
      norm_num
      have pp := errors_pos (j+1)
      have non : 0≤(1/2:ℚ)^U.card := by positivity
      constructor <;> linarith [pp.1,pp.2]
    · obtain ⟨v,hv⟩ := nonempty_iff_ne_empty.mpr empty
      let T := V.erase v
      let V' := available P.before v T
      let U' := available P.before v U
      have sub : T⊆V := erase_subset ..
      have vd : Disjoint U T := dis.mono_right sub
      have fit : T.card≤j := by have := card_erase_add_one hv; dsimp [T]; omega
      have split : U∪V=insert v (U∪T) := by
        rw [union_comm U T,←insert_union,union_comm U V]
        simp [T,hv]
      have av : available P.before v (U∪T)=U'∪V' := filter_union ..
      have separate : v∉U := fun h => disjoint_left.mp dis h hv
      have new : v∉U∪T := by simp [T,separate]
      have p := ih U T vd anti fit
      have subU : U'⊆U := filter_subset ..
      have subV : V'⊆T := filter_subset ..
      have q := ih U' V' (vd.mono subU subV) (anti_hereditary anti subU) ((card_le_card subV).trans fit)
      have small : (1/2:ℚ)^U'.card≤1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [split,independence_insert P _ _ new,av]
      dsimp only [errors]
      constructor <;> linarith [p.1,p.2,q.1,q.2]

theorem six_antichain_eval {P : CausalSet (Fin 9)} [DecidableRel P.before] {U : Finset (Fin 9)}
    (size : U.card=6) (anti : AntiSet P.before U) : independence P.before univ (-(1/2))<1 := by
  have dis : Disjoint U Uᶜ := disjoint_compl_right
  have num : Uᶜ.card≤3 := by simp [card_compl,size]
  have large := (cover_bounds P 3 U Uᶜ dis anti num).2
  rw [union_compl,size] at large
  norm_num [errors] at large
  linarith

#print axioms six_antichain_eval

end DeckLocal.Seventeen
