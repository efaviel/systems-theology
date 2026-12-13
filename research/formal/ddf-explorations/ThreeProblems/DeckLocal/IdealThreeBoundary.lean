import DeckLocal.IdealThreeNine
import DeckLocal.IdealRefined

/-! Three exceptional principal ideals form one interval among all the other
ideals. There can be at most one event among the three that precedes another. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

variable {n : ℕ} {r : Fin n → Fin n → Prop} {C : Finset (Fin n)}

def PastSubset (r : Fin n → Fin n → Prop) (a b : Fin n) : Prop := ∀ x,r x a → r x b

private theorem past_refl (a : Fin n) : PastSubset r a a := fun _ h => h
private theorem past_trans {a b c : Fin n} (h : PastSubset r a b) (g : PastSubset r b c) :
    PastSubset r a c := fun x hx => g x (h x hx)

theorem ordinary_of_notMem {z : Fin n} (hz : z∉exceptionalIdeals r) : ComparableIdeal r z := by
  classical
  simpa [exceptionalIdeals] using hz

theorem exceptional_neighbor {x : Fin n} (ex : x∈exceptionalIdeals r) :
    ∃ y∈exceptionalIdeals r,¬PastSubset r x y ∧ ¬PastSubset r y x := by
  classical
  have no : ¬ComparableIdeal r x := by simpa [exceptionalIdeals] using ex
  unfold ComparableIdeal at no
  push Not at no
  obtain ⟨y,xy,yx⟩ := no
  refine ⟨y,?_,?_,?_⟩
  · by_contra out
    rcases ordinary_of_notMem out x with inc|inc
    · obtain ⟨a,ha,na⟩ := yx
      exact na (inc a ha)
    · obtain ⟨a,ha,na⟩ := xy
      exact na (inc a ha)
  · obtain ⟨a,ha,na⟩ := yx
    exact fun l => na (l a ha)
  · obtain ⟨a,ha,na⟩ := xy
    exact fun l => na (l a ha)

theorem three_boundary (small : (exceptionalIdeals r).card≤3) {z : Fin n} (out : z∉exceptionalIdeals r) :
    (∀ a∈exceptionalIdeals r,PastSubset r z a) ∨ (∀ a∈exceptionalIdeals r,PastSubset r a z) := by
  classical
  have ord := ordinary_of_notMem out
  by_cases lower : ∀ a∈exceptionalIdeals r,PastSubset r z a
  · exact Or.inl lower
  right
  intro b hb
  by_contra nb
  simp only [not_forall] at lower
  obtain ⟨a,ha,na⟩ := lower
  have az := (ord a).resolve_right na
  have zb := (ord b).resolve_left nb
  obtain ⟨u,hu,au,ua⟩ := exceptional_neighbor ha
  obtain ⟨v,hv,bv,vb⟩ := exceptional_neighbor hb
  have nu : ¬PastSubset r z u := fun su => au (past_trans az su)
  have uz := (ord u).resolve_right nu
  have nv : ¬PastSubset r v z := fun sv => vb (past_trans sv zb)
  have zv := (ord v).resolve_left nv
  have ab : a≠b := fun e => na (e ▸ zb)
  have av : a≠v := fun e => na (e ▸ zv)
  have ub : u≠b := fun e => nu (e ▸ zb)
  have uv : u≠v := fun e => nu (e ▸ zv)
  have an : a≠u := fun e => au (e ▸ past_refl a)
  have bn : b≠v := fun e => bv (e ▸ past_refl b)
  have cnt : ({a,u,b,v} : Finset (Fin n)).card=4 := by simp [an,ab,av,ub,uv,bn]
  have sub : ({a,u,b,v} : Finset (Fin n))⊆exceptionalIdeals r := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro ha (And.intro hu (And.intro hb hv))
  have := card_le_card sub
  omega

theorem unique_internal_source (P : CausalSet (Fin n)) [DecidableRel P.before]
    (small : (exceptionalIdeals P.before).card≤3) {x y : Fin n}
    (hx : x∈exceptionalIdeals P.before) (hy : y∈exceptionalIdeals P.before)
    (ax : x∈partialRows P.before (exceptionalIdeals P.before)) (ay : y∈partialRows P.before (exceptionalIdeals P.before)) :
    x=y := by
  classical
  obtain ⟨a,ha,xa⟩ := (partial_witness ax).1
  obtain ⟨b,hb,yb⟩ := (partial_witness ay).1
  have trans {p q : Fin n} (h : P.before p q) : PastSubset P.before p q := fun _ w => P.trans w h
  have xa' : x≠a := fun e => P.irrefl a (e ▸ xa)
  obtain ⟨u,hu,xu,ux⟩ := exceptional_neighbor hx
  have xu' : x≠u := fun e => xu (e ▸ past_refl x)
  have au' : a≠u := fun e => xu (e ▸ trans xa)
  have sub : ({x,a,u} : Finset (Fin n)) ⊆ exceptionalIdeals P.before := by
    simpa only [insert_subset_iff,singleton_subset_iff] using And.intro hx (And.intro ha hu)
  have eqn := Finset.eq_of_subset_of_card_le sub (show (exceptionalIdeals P.before).card≤({x,a,u} : Finset (Fin n)).card by simpa [xa',xu',au'] using small)
  have list {t : Fin n} (ht : t∈exceptionalIdeals P.before) : t=x ∨ t=a ∨ t=u := by
    simpa [← eqn] using ht
  obtain ⟨v,hv,av,va⟩ := exceptional_neighbor ha
  have vu : v=u := by
    rcases list hv with vx|va'|vu
    · exact (va (vx ▸ trans xa)).elim
    · exact (av (va'.symm ▸ past_refl a)).elim
    · exact vu
  subst v
  rcases list hy with h|h|h
  · exact h.symm
  · subst y
    rcases list hb with bx|ba|bu
    · exact (P.asymm xa (bx ▸ yb)).elim
    · exact (P.irrefl a (ba ▸ yb)).elim
    · exact (av (bu ▸ trans yb)).elim
  · subst y
    rcases list hb with bx|ba|bu
    · exact (ux (bx ▸ trans yb)).elim
    · exact (va (ba ▸ trans yb)).elim
    · exact (P.irrefl u (bu ▸ yb)).elim

#print axioms three_boundary
#print axioms unique_internal_source

end DeckLocal.Ideal

