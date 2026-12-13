import Mathlib.GroupTheory.Perm.Cycle.Type
import DeckLocal.DeletionKelly

/-! Order-five symmetry on fourteen points. The fixed nine-subsets consist
of four fixed points together with one of two moving orbits. Their two
directed card types can be read by reducing ordinary multiplicities mod 5. -/

namespace DeckFork.SeventeenAnchor.ModFive
open Finset DeckLocal.Deletion Function
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped BigOperators

def rotate (i : Fin 14) : Fin 14 := ![1,2,3,4,0,6,7,8,9,5,10,11,12,13] i
def rotation : Fin 14 ↪ Fin 14 := ⟨rotate,fun {_ _} h => (show ∀ i j,rotate i=rotate j → i=j by decide +kernel) _ _ h⟩
def first : Finset (Fin 14) := {0,1,2,3,4,10,11,12,13}
def second : Finset (Fin 14) := {5,6,7,8,9,10,11,12,13}
def firstBlock : Finset (Fin 14) := {0,1,2,3,4}
def secondBlock : Finset (Fin 14) := {5,6,7,8,9}
def fixedBlock : Finset (Fin 14) := {10,11,12,13}

private theorem distinct : first≠second := by decide +kernel
private theorem turn_period : (fun U : Finset (Fin 14) => U.map rotation)^[5]=id := by
  funext U
  change ((((U.map rotation).map rotation).map rotation).map rotation).map rotation = U
  simp only [map_map]
  rw [show ((((rotation.trans rotation).trans rotation).trans rotation).trans rotation)=Function.Embedding.refl _ by
    apply Function.Embedding.ext
    exact (show ∀ x : Fin 14,rotate (rotate (rotate (rotate (rotate x))))=x by decide +kernel)]
  exact map_refl

private theorem invariant_nine (U : Finset (Fin 14)) (size : U.card=9) :
    U.map rotation=U ↔ U=first ∨ U=second := by
  constructor
  · intro perm
    have step (x : Fin 14) : rotate x∈U ↔ x∈U := by
      constructor
      · intro hx
        have h : rotation x∈U.map rotation := by rw [perm]; exact hx
        obtain ⟨y,hy,e⟩ := mem_map.1 h
        exact rotation.injective e ▸ hy
      · intro hx
        exact perm ▸ mem_map_of_mem rotation hx
    have move (x : Fin 14) (j : ℕ) : (rotate^[j]) x∈U ↔ x∈U := by
      induction j with
      | zero => rfl
      | succ j ih => rw [iterate_succ_apply',step,ih]
    have orbitA : ∀ i∈firstBlock,∃ j : Fin 5,(rotate^[j.val]) 0=i := by decide +kernel
    have orbitB : ∀ i∈secondBlock,∃ j : Fin 5,(rotate^[j.val]) 5=i := by decide +kernel
    have a (i) (hi : i∈firstBlock) : i∈U ↔ 0∈U := by
      obtain ⟨j,rfl⟩ := orbitA i hi
      exact move 0 j
    have b (i) (hi : i∈secondBlock) : i∈U ↔ 5∈U := by
      obtain ⟨j,rfl⟩ := orbitB i hi
      exact move 5 j
    by_cases ha : 0∈U <;> by_cases hb : 5∈U
    · have sub : firstBlock∪secondBlock⊆U := fun i hi => (mem_union.1 hi).elim
        (fun h => (a i h).2 ha) (fun h => (b i h).2 hb)
      have large := card_le_card sub
      rw [show (firstBlock∪secondBlock).card=10 by decide +kernel,size] at large
      omega
    · left
      apply eq_of_subset_of_card_le _ (by rw [size]; decide +kernel)
      intro i hi
      have cases : i∈first ∨ i∈secondBlock := (show ∀ t,t∈first ∨ t∈secondBlock by decide +kernel) _
      exact cases.resolve_right (fun h => hb ((b i h).1 hi))
    · right
      apply eq_of_subset_of_card_le _ (by rw [size]; decide +kernel)
      intro i hi
      have cases : i∈second ∨ i∈firstBlock := (show ∀ t,t∈second ∨ t∈firstBlock by decide +kernel) _
      exact cases.resolve_right (fun h => ha ((a i h).1 hi))
    · have sub : U⊆fixedBlock := by
        intro i hi
        have cases : i∈fixedBlock ∨ i∈firstBlock ∨ i∈secondBlock :=
          (show ∀ t,t∈fixedBlock ∨ t∈firstBlock ∨ t∈secondBlock by decide +kernel) _
        exact cases.resolve_right fun h => h.elim (fun h => ha ((a i h).1 hi)) (fun h => hb ((b i h).1 hi))
      have small := card_le_card sub
      rw [size,show fixedBlock.card=4 by decide +kernel] at small
      omega
  · rintro (rfl|rfl) <;> decide +kernel

section Count
open scoped Classical
noncomputable section

/-- A period-five symmetry preserves each occurrence fiber. Every moving
orbit contributes zero to that fiber's residue. -/
theorem fixed_count {A : Type} [Fintype A] (f : A→A) (five : f^[5]=id)
    (D : A→Prop) (closed : ∀ x,D x → D (f x)) :
    Nat.card {x // D x} ≡ Nat.card {x // D x ∧ f x=x} [MOD 5] := by
  let g (x : Subtype D) : Subtype D := ⟨f x.val,closed _ x.property⟩
  have period : g^[5]=id := by
    funext x
    exact Subtype.ext (congrFun five x.val)
  have : Fact (Nat.Prime 5) := ⟨by decide⟩
  have h := Equiv.Perm.card_fixedPoints_modEq (f:=g) (p:=5) (n:=1) (by simpa using period)
  let e : g.fixedPoints ≃ {x // D x ∧ f x=x} :=
    { toFun := fun t => ⟨t.val.val,t.val.property,congrArg Subtype.val t.property⟩
      invFun := fun t => ⟨⟨t.val,t.property.1⟩,Subtype.ext t.property.2⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  rw [Nat.card_eq_fintype_card,Nat.card_eq_fintype_card]
  exact (Fintype.card_congr e) ▸ h

def packet (q : Fin 14 → Fin 14 → Prop) : Multiset Shape :=
  {shape (restrict q first),shape (restrict q second)}

private theorem card_values (q : Fin 14 → Fin 14 → Prop) (t : Shape) :
    Fintype.card {U : Finset (Fin 14) // U.card=9 ∧ shape (restrict q U)=t}
      = (induced q univ 9).count t := by
  classical
  rw [Fintype.card_subtype,induced,Multiset.count_map]
  change (univ.filter (fun U : Finset (Fin 14) => U.card=9 ∧ shape (restrict q U)=t)).card =
    (((univ:Finset (Fin 14)).powersetCard 9).filter (fun U => t=shape (restrict q U))).card
  apply congrArg Finset.card
  ext U
  simp only [mem_filter,mem_univ,true_and,mem_powersetCard,subset_univ,eq_comm]

private theorem fixed_values (q : Fin 14 → Fin 14 → Prop) (t : Shape) :
    Fintype.card {U : Finset (Fin 14) // (U.card=9 ∧ shape (restrict q U)=t) ∧ U.map rotation=U}
      = (packet q).count t := by
  classical
  rw [Fintype.card_subtype]
  have eq : univ.filter (fun U : Finset (Fin 14) => (U.card=9 ∧ shape (restrict q U)=t) ∧ U.map rotation=U)=
      ({first,second}:Finset _).filter (fun U => t=shape (restrict q U)) := by
    ext U
    simp only [mem_filter,mem_univ,true_and,mem_insert,mem_singleton]
    constructor
    · rintro ⟨⟨size,hit⟩,fixed⟩
      exact ⟨(invariant_nine U size).1 fixed,hit.symm⟩
    · rintro ⟨(rfl|rfl),hit⟩
      · exact ⟨⟨by decide +kernel,hit.symm⟩,by decide +kernel⟩
      · exact ⟨⟨by decide +kernel,hit.symm⟩,by decide +kernel⟩
  rw [eq]
  rw [card_filter,sum_insert (show first∉({second}:Finset _) by simpa only [mem_singleton] using distinct),sum_singleton]
  simp only [packet]
  split_ifs <;> simp_all

theorem residue (q : Fin 14 → Fin 14 → Prop) (invariant : ∀ x y,q (rotate x) (rotate y) ↔ q x y)
    (t : Shape) : (induced q univ 9).count t ≡ (packet q).count t [MOD 5] := by
  classical
  let D (U : Finset (Fin 14)) := U.card=9 ∧ shape (restrict q U)=t
  have closed (U) (h : D U) : D (U.map rotation) := by
    have same : shape (restrict q U)=shape (restrict q (U.map rotation)) :=
      shape_eq_iff.2 ⟨{toEquiv := U.equivMap rotation,map_rel_iff' := fun {_ _} => invariant _ _}⟩
    exact ⟨(card_map rotation).trans h.1,same.symm.trans h.2⟩
  have h := fixed_count (fun U : Finset (Fin 14) => U.map rotation) turn_period D closed
  rw [←card_values q t,←fixed_values q t,←Nat.card_eq_fintype_card,←Nat.card_eq_fintype_card]
  exact h

/-- The exact unordered pair of fixed directed card types is determined
for any two relations preserved by this permutation. -/
theorem packet_of_deck {r s : Fin 14 → Fin 14 → Prop} [DecidableRel r] [DecidableRel s]
    (rr : ∀ x y,r (rotate x) (rotate y) ↔ r x y) (ss : ∀ x y,s (rotate x) (rotate y) ↔ s x y)
    (deck : SameDeck r s 9) : packet r=packet s := by
  classical
  apply Multiset.ext.2
  intro t
  have same := induced_of_sameDeck deck
  have ar := residue r rr t
  rw [same] at ar
  have con := ar.symm.trans (residue s ss t)
  have small (q : Fin 14 → Fin 14 → Prop) : (packet q).count t<5 := by
    have h := Multiset.count_le_card t (packet q)
    have c : (packet q).card=2 := by simp [packet]
    omega
  exact Nat.ModEq.eq_of_lt_of_lt con (small r) (small s)

theorem packet_of_reversal {q : Fin 14 → Fin 14 → Prop} [DecidableRel q]
    (invariant : ∀ x y,q (rotate x) (rotate y) ↔ q x y) (deck : SameDeck q (fun x y => q y x) 9) :
    packet q=packet (fun x y => q y x) :=
  packet_of_deck invariant (fun x y => invariant y x) deck

#print axioms fixed_count
#print axioms packet_of_reversal
end
end Count
end DeckFork.SeventeenAnchor.ModFive

