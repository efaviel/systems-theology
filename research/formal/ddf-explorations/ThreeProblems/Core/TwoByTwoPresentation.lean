import Core.TwoByTwoBounds
import FastChiral.TwoEndsModel

/-! Every order with two disjoint minima and maxima and no four-chain has
the nine-cell presentation used by the five-card reversal test. -/

namespace ThreeProblems.Core.TwoByTwoAnchor

open FastChiral.TwoEnds
open scoped Classical
noncomputable section

private def mark (p : Bool → Bool) : FastChiral.TwoEnds.Tag :=
  if p false then if p true then none else some false else some true

private theorem read_mark (p : Bool → Bool) (has : ∃ i,p i=true) (i : Bool) :
    touches i (mark p)=p i := by
  cases a : p false <;> cases b : p true <;> cases i <;> simp_all [mark,touches]

theorem presentation {V : Type} [Fintype V] (r : V → V → Prop) [DecidableRel r]
    (short : NoFour r) (lo : (bottoms r).ncard=2) (hi : (tops r).ncard=2)
    (sep : Disjoint (bottoms r) (tops r)) :
    ∃ (T : Table) (B : FastChiral.TwoEnds.Boundary),Nonempty (r ≃r raw T B) := by
  classical
  let L : Bool ≃ bottoms r := Fintype.equivOfCardEq (by rw [Set.fintypeCard_eq_ncard,lo]; decide)
  let H : Bool ≃ tops r := Fintype.equivOfCardEq (by rw [Set.fintypeCard_eq_ncard,hi]; decide)
  let R := {x : V // x∉bottoms r}
  let Z := {x : R // x.1∉tops r}
  let value (z : Z) : V := z.1.1
  have witnesses (z : Z) : (∃ i,r (L i).1 (value z)) ∧ ∃ j,r (value z) (H j).1 := by
    have lower := z.1.2
    have upper := z.2
    change ¬∀ y,¬r y (value z) at lower
    change ¬∀ y,¬r (value z) y at upper
    push Not at lower upper
    obtain ⟨u,uz⟩ := lower
    obtain ⟨v,zv⟩ := upper
    have ul : u∈bottoms r := fun w wu => short _ _ _ _ wu uz zv
    have vh : v∈tops r := fun w vw => short _ _ _ _ uz zv vw
    obtain ⟨i,ei⟩ := L.surjective ⟨u,ul⟩
    obtain ⟨j,ej⟩ := H.surjective ⟨v,vh⟩
    exact ⟨⟨i,by rw [ei]; exact uz⟩,⟨j,by rw [ej]; exact zv⟩⟩
  let ltg (z : Z) := mark (fun i => decide (r (L i).1 (value z)))
  let htg (z : Z) := mark (fun i => decide (r (value z) (H i).1))
  have left (z : Z) (i : Bool) : touches i (ltg z)=decide (r (L i).1 (value z)) :=
    read_mark _ (by obtain ⟨j,e⟩ := (witnesses z).1; exact ⟨j,decide_eq_true e⟩) i
  have right (z : Z) (i : Bool) : touches i (htg z)=decide (r (value z) (H i).1) :=
    read_mark _ (by obtain ⟨j,e⟩ := (witnesses z).2; exact ⟨j,decide_eq_true e⟩) i
  let Row (a : FastChiral.TwoEnds.Tag) := {x : Z // ltg x=a}
  let Cell (a b : FastChiral.TwoEnds.Tag) := {x : Row a // htg x.1=b}
  let T (a b : FastChiral.TwoEnds.Tag) := Fintype.card (Cell a b)
  let key (a b : FastChiral.TwoEnds.Tag) : Fin (T a b) ≃ Cell a b := (Fintype.equivFin _).symm
  let gr (a : FastChiral.TwoEnds.Tag) : (Σ b,Fin (T a b)) ≃ Row a :=
    (Equiv.sigmaCongrRight (key a)).trans (Equiv.sigmaFiberEquiv (fun x : Row a => htg x.1))
  let g : Middle T ≃ Z := (Equiv.sigmaCongrRight gr).trans (Equiv.sigmaFiberEquiv ltg)
  have li (m : Middle T) : ltg (g m)=m.1 := (key _ _ m.2.2).1.2
  have hj (m : Middle T) : htg (g m)=m.2.1 := (key _ _ m.2.2).2
  let topR : tops r ≃ {z : R // ¬z.1∉tops r} := {
    toFun := fun z => ⟨⟨z.1,fun a => Set.disjoint_left.mp sep a z.2⟩,not_not_intro z.2⟩
    invFun := fun z => ⟨z.1.1,not_not.mp z.2⟩
    left_inv := fun _ => rfl
    right_inv := fun _ => rfl }
  let e : Vertex T ≃ V := (L.sumCongr ((g.sumCongr (H.trans topR)).trans
    (Equiv.sumCompl (fun x : R => x.1∉tops r)))).trans (Equiv.sumCompl (fun x => x∈bottoms r))
  let B (i j : Bool) := decide (r (L i).1 (H j).1)
  have antichain (u v : Z) : ¬r (value u) (value v) := by
    obtain ⟨i,iu⟩ := (witnesses u).1
    obtain ⟨j,vj⟩ := (witnesses v).2
    exact fun uv => short _ _ _ _ iu uv vj
  have agree : ∀ x y : Vertex T, r (e x) (e y) ↔ raw T B x y := by
    intro x y
    rcases x with i|(u|i) <;> rcases y with j|(v|j)
    · exact iff_false_intro ((L j).2 _)
    · change r (L i).1 (value (g v)) ↔ touches i v.1=true
      rw [←li v,left,decide_eq_true_eq]
    · change r (L i).1 (H j).1 ↔ decide (r (L i).1 (H j).1)=true
      simp only [decide_eq_true_eq]
    · exact iff_false_intro ((L j).2 _)
    · exact iff_false_intro (antichain (g u) (g v))
    · change r (value (g u)) (H j).1 ↔ touches j u.2.1=true
      rw [←hj u,right,decide_eq_true_eq]
    · exact iff_false_intro ((H i).2 _)
    · exact iff_false_intro ((H i).2 _)
    · exact iff_false_intro ((H i).2 _)
  let f : raw T B ≃r r := ⟨e,fun {_ _} => agree _ _⟩
  exact ⟨T,B,⟨f.symm⟩⟩

theorem disjoint_ends {V : Type} [Nontrivial V] {r : V → V → Prop}
    (conn : DeckLocal.Components.Connected r) : Disjoint (bottoms r) (tops r) := by
  apply Set.disjoint_left.mpr
  intro x bot top
  have step (v w : V) (edge : r v w) : v=x ↔ w=x := by
    constructor
    · rintro rfl
      exact (top w edge).elim
    · rintro rfl
      exact (bot v edge).elim
  obtain ⟨y,ne⟩ := exists_ne x
  exact ne ((DeckLocal.Components.walk_keeps (·=x) step (conn.2 x y)).mp rfl)

#print axioms presentation
#print axioms disjoint_ends
end
end ThreeProblems.Core.TwoByTwoAnchor
