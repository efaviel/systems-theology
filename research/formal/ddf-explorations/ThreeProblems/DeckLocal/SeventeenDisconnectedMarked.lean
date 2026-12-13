import DeckLocal.SeventeenDisconnectedPatterns

/-! When all marked occurrences are components in the source, one further
vertex certifies closure of every matched marked occurrence in the target. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Overlaps
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {I : Type} [Fintype I] {n k : ℕ}

def factors (L : List (I × Line)) (c : I → Color) : ℤ := (L.map (fun z => z.2.eval (c z.1))).prod

theorem pattern_list {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (fit : k≤n) (H : I → I → Bool) (L : List (I × Line))
    (budget : Fintype.card I+L.length≤k) :
    (∑ a∈copies H r,factors L (fun i => color r (a i)))=∑ b∈copies H s,factors L (fun i => color s (b i)) := by
  have eq (c : I → Color) : (∏ j : Fin L.length,(L.get j).2.eval (c (L.get j).1))=factors L c := by
    rw [←List.prod_ofFn]
    calc
      _ = ((List.ofFn L.get).map (fun z : I × Line => z.2.eval (c z.1))).prod :=
        congrArg List.prod (List.map_ofFn ..).symm
      _ = _ := by simp [factors]
  have raw := pattern_factors hd fit H L.get (by simpa using budget)
  exact (sum_congr rfl (fun a _ => (eq (fun t => color r (a t))).symm)).trans
    (raw.trans (sum_congr rfl (fun b _ => eq (fun t => color s (b t)))))

noncomputable def marked (H : I → I → Bool) (r : Fin n → Fin n → Prop) [DecidableRel r] (i : I) (o : Color) :=
  (copies H r).filter fun a => color r (a i)=o

theorem marked_factors {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (fit : k≤n) (H : I → I → Bool) (i : I) (o : Color) (L : List Line)
    (live : value L o≠0)
    (ar : ∀ a∈copies H r,color r (a i)≠o → value L (color r (a i))=0)
    (as' : ∀ a∈copies H s,color s (a i)≠o → value L (color s (a i))=0) (T : List (I × Line))
    (budget : Fintype.card I+L.length+T.length≤k) :
    (∑ a∈marked H r i o,factors T (fun t => color r (a t))) =
      ∑ b∈marked H s i o,factors T (fun t => color s (b t)) := by
  let G := L.map (fun f => (i,f)) ++ T
  have parse (c : I → Color) : factors G c=value L (c i)*factors T c := by
    simp [G,factors,value,List.map_map,Function.comp_def]
  have reweight (q : Fin n → Fin n → Prop) [DecidableRel q]
      (dis : ∀ a∈copies H q,color q (a i)≠o → value L (color q (a i))=0) :
      (∑ a∈copies H q,factors G (fun t => color q (a t))) =
      value L o*∑ a∈marked H q i o,factors T (fun t => color q (a t)) := by
    rw [marked,mul_sum,sum_filter]
    apply sum_congr rfl
    intro a ha
    by_cases yes : color q (a i)=o
    · simp [parse,yes]
    · simp [parse,yes,dis a ha yes]
  have eq := pattern_list hd fit H G (by simpa [G,Nat.add_assoc] using budget)
  rw [reweight r ar,reweight s as'] at eq
  exact mul_left_cancel₀ live eq

abbrev Clean (_H : I → I → Bool) (q : Fin n → Fin n → Prop) (a : I → Fin n) : Prop :=
  ∀ i y,q (a i) y ∨ q y (a i) → y∈Set.range a

private def arity (H : I → I → Bool) (i : I) : ℕ :=
  (univ.filter (fun j => H i j=true)).card + (univ.filter (fun j => H j i=true)).card

private def bothDeg : Line := ⟨0,1,1⟩

private theorem sat (H : I → I → Bool) (q : Fin n → Fin n → Prop) [DecidableRel q]
    {a : I → Fin n} (ok : IsCopy H q a) (i : I) :
    (arity H i ≤ (color q (a i)).1+(color q (a i)).2) ∧
      (arity H i = (color q (a i)).1+(color q (a i)).2 ↔
        ∀ y,q (a i) y ∨ q y (a i) → y∈Set.range a) := by
  classical
  let g : I ↪ Fin n := ⟨a,ok.1⟩
  let P := (univ.filter (fun j => H i j=true)).map g
  let Q := (univ.filter (fun j => H j i=true)).map g
  let V := univ.filter (q (a i))
  let W := univ.filter (fun y => q y (a i))
  have p : P⊆V := by
    rintro _ hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true ((ok.2 i j).trans (mem_filter.mp hj).2)⟩
  have b : Q⊆W := by
    rintro _ hz
    obtain ⟨j,hj,rfl⟩ := mem_map.mp hz
    exact mem_filter.mpr ⟨mem_univ _,of_decide_eq_true ((ok.2 j i).trans (mem_filter.mp hj).2)⟩
  have po := card_le_card p
  have bo := card_le_card b
  have ar : arity H i=P.card+Q.card := by simp [arity,P,Q]
  change _ ∧ (arity H i=V.card+W.card ↔ _)
  rw [ar]
  refine ⟨Nat.add_le_add po bo,?_,?_⟩
  · intro eqn y adj
    have A := eq_of_subset_of_card_le p (by omega)
    have B := eq_of_subset_of_card_le b (by omega)
    rcases adj with h|h
    · obtain ⟨j,_,y⟩ := mem_map.mp (show y∈P from A ▸ mem_filter.mpr ⟨mem_univ _,h⟩)
      exact ⟨j,y⟩
    · obtain ⟨j,_,y⟩ := mem_map.mp (show y∈Q from B ▸ mem_filter.mpr ⟨mem_univ _,h⟩)
      exact ⟨j,y⟩
  · intro closed
    have pv : V⊆P := by
      intro z hz
      have zle := (mem_filter.mp hz).2
      obtain ⟨j,rfl⟩ := closed z (.inl zle)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(ok.2 i j).symm.trans (decide_eq_true zle)⟩,rfl⟩
    have qw : W⊆Q := by
      intro z hz
      have zle := (mem_filter.mp hz).2
      obtain ⟨j,rfl⟩ := closed z (.inr zle)
      exact mem_map.mpr ⟨j,mem_filter.mpr ⟨mem_univ _,(ok.2 j i).symm.trans (decide_eq_true zle)⟩,rfl⟩
    rw [Subset.antisymm p pv,Subset.antisymm b qw]

/-- A polynomial on the root degree selects a family of induced copies.
If all source copies thereby selected are closed, every target copy
selected by the same test is closed and the multiplicities agree. -/
theorem marked_component_transfer {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (hd : SameDeck r s k) (fit : k≤n) (H : I → I → Bool) (i : I) (o : Color) (L : List Line)
    (live : value L o≠0)
    (ar : ∀ a∈copies H r,color r (a i)≠o → value L (color r (a i))=0)
    (as' : ∀ a∈copies H s,color s (a i)≠o → value L (color s (a i))=0)
    (budget : Fintype.card I+L.length+1≤k)
    (good : ∀ a∈marked H r i o,Clean H r a) :
    (marked H r i o).card=(marked H s i o).card ∧ ∀ b∈marked H s i o,Clean H s b := by
  classical
  have obs := marked_factors hd fit H i o L live ar as'
  have zero := obs [] (by simp; omega)
  simp only [factors,List.map_nil,List.prod_nil,sum_const,nsmul_eq_mul,mul_one] at zero
  have sizes : (marked H r i o).card=(marked H s i o).card := by exact_mod_cast zero
  refine ⟨sizes,?_⟩
  intro b hb t
  have one := obs [(t,bothDeg)] (by simpa using budget)
  let S := marked H r i o
  let T := marked H s i o
  let f (q : Fin n → Fin n → Prop) [DecidableRel q] (a : I → Fin n) :=
    (color q (a t)).1+(color q (a t)).2
  have eval (c : I → Color) : factors [(t,bothDeg)] c=(c t).1+((c t).2:ℤ) := by simp [factors,bothDeg,Line.eval]
  simp only [eval] at one
  have nz : (∑ a∈S,f r a) = ∑ a∈T,f s a := by exact_mod_cast one
  have same (a) (ha : a∈S) : arity H t=f r a :=
    ((sat H r (mem_copies.mp (mem_filter.mp ha).1) t).2).mpr (good a ha t)
  have lower (a) (ha : a∈T) : arity H t≤f s a := (sat H s (mem_copies.mp (mem_filter.mp ha).1) t).1
  have equal : (∑ _∈T,arity H t)=∑ a∈T,f s a := by
    calc
      _ = ∑ _∈S,arity H t := by simp [S,T,sizes]
      _ = ∑ a∈S,f r a := sum_congr rfl same
      _ = _ := nz
  have atB : arity H t=f s b := (sum_eq_sum_iff_of_le (fun a ha => lower a ha)).mp equal b hb
  exact ((sat H s (mem_copies.mp (mem_filter.mp hb).1) t).2).mp atB

#print axioms marked_component_transfer

end DeckLocal.Seventeen
