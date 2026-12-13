import Core.WeightedAnchors

/-! If every marked tuple covers all comparisons, matching its
signature populations gives a global directed isomorphism. Two spare
points test the covering condition in every competing order. -/

namespace ThreeProblems.Core.WeightedAnchors

open Finset DeckFork DeckFork.SeventeenAnchor DeckLocal.Overlaps
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

variable {M V : Type} [Fintype M] [Fintype V] {n k : ℕ}
  {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

def Covers (r : Fin n → Fin n → Prop) (a : M → Fin n) : Prop :=
  ∀ x y,r x y → x∈Set.range a ∨ y∈Set.range a

private def gap (M : Type) [Fintype M] : BoolProbe (M ⊕ Fin 2) := fun E A =>
  decide (A (.inr 0) (.inr 1)=true ∧ (∀ i,E (.inl i) (.inr 0)=false) ∧ (∀ i,E (.inl i) (.inr 1)=false))

private theorem gap_at (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) :
    0 < rooted r (indicator (gap M)) a ↔ ¬Covers r a := by
  rw [occurs_iff]
  constructor
  · rintro ⟨f,h⟩ hc
    change decide (decide (r (f 0) (f 1))=true ∧ (∀ i,decide (a i=f 0)=false) ∧ (∀ i,decide (a i=f 1)=false))=true at h
    simp only [decide_eq_true_eq,decide_eq_false_iff_not] at h
    rcases hc (f 0) (f 1) h.1 with ⟨i,eq⟩|⟨i,eq⟩
    · exact h.2.1 i eq
    · exact h.2.2 i eq
  · intro no
    unfold Covers at no
    push Not at no
    obtain ⟨x,y,edge,hx,hy⟩ := no
    let f : Fin 2 → Fin n := ![x,y]
    refine ⟨f,?_⟩
    change decide (decide (r x y)=true ∧ (∀ i,decide (a i=x)=false) ∧ (∀ i,decide (a i=y)=false))=true
    simp only [decide_eq_true_eq,decide_eq_false_iff_not]
    exact ⟨edge,fun i eq => hx ⟨i,eq⟩,fun i eq => hy ⟨i,eq⟩⟩

private theorem gap_nonneg (r : Fin n → Fin n → Prop) [DecidableRel r] (a : M → Fin n) :
    0 ≤ rooted r (indicator (gap M)) a := by
  unfold rooted
  apply sum_nonneg
  intro f _
  unfold evalProbe indicator
  split <;> decide

private def edgeRule (x y : Tag M) : Bool := decide ((∃ i,(x i).1=true ∧ (y i).2.1=true) ∨
  ∃ i,(y i).1=true ∧ (x i).2.2=true)

private theorem rule_at {r : Fin n → Fin n → Prop} [DecidableRel r] {a : M → Fin n} (hc : Covers r a) (x y : Fin n) :
    decide (r x y)=edgeRule (signature r a x) (signature r a y) := by
  unfold edgeRule signature
  apply Bool.eq_iff_iff.mpr
  simp only [decide_eq_true_eq]
  constructor
  · intro edge
    rcases hc x y edge with ⟨i,eq⟩|⟨i,eq⟩
    · exact .inl ⟨i,eq,eq.symm ▸ edge⟩
    · exact .inr ⟨i,eq,eq.symm ▸ edge⟩
  · rintro (⟨i,rfl,h⟩|⟨i,rfl,h⟩) <;> exact h

theorem cover_reconstruct (deck : SameDeck r s k) (room : k ≤ n) (G : Probe (M ⊕ V)) {c : ℤ} (nc : c≠0)
    (four : Fintype.card M+4*Fintype.card V ≤ k) (source : ∀ a,rooted r G a=0 ∨ rooted r G a=c)
    (budget : Fintype.card M+Fintype.card V+(selected r G c).card ≤ k)
    (test : Fintype.card M+Fintype.card V+2 ≤ k) (covers : ∀ a,rooted r G a=c → Covers r a)
    (has : ∃ a,rooted r G a=c) : Nonempty (r ≃r s) := by
  classical
  obtain ⟨a,ha⟩ := has
  obtain ⟨b,hb,pops⟩ := selected_match deck room G nc four source budget a ha
  have total := selected_test deck room G nc four source (indicator (gap M)) (by simpa only [Fintype.card_fin] using test)
  have zero : ∑ z∈selected r G c,rooted r (indicator (gap M)) z=0 := by
    apply sum_eq_zero
    intro z hz
    have no := covers z (mem_filter.mp hz).2
    exact le_antisymm (le_of_not_gt (fun pos => ((gap_at r z).mp pos) no)) (gap_nonneg r z)
  have zb := (sum_eq_zero_iff_of_nonneg (fun z (_ : z∈selected s G c) => gap_nonneg s z)).mp
    (total.symm.trans zero) b (mem_filter.mpr ⟨mem_univ _,hb⟩)
  have other : Covers s b := by
    by_contra no
    exact ((gap_at s b).mpr no).ne' zb
  obtain ⟨e,_⟩ := iso_of_signatures a b edgeRule pops (rule_at (covers a ha)) (rule_at other)
  exact ⟨e⟩

#print axioms cover_reconstruct
end
end ThreeProblems.Core.WeightedAnchors
