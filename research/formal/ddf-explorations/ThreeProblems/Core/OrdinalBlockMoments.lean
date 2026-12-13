import Core.OrdinalBlocks

/-! Degree-weighted embedding sums distinguish the positions of complete
ordinal blocks. A marker costs one extra vertex of the directed deck. -/

namespace ThreeProblems.Core.OrdinalBlocks

open Finset DeckLocal.Overlaps DeckLocal.Components DeckLocal.Separation
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

local instance embeddingsFiniteType {A B : Type} [Finite A] [Finite B]
    (p : A → A → Prop) (q : B → B → Prop) : Fintype (p ↪r q) := Fintype.ofFinite _

variable {n k : ℕ} {I J F : Type} [Fintype I] [Fintype J] [LinearOrder J] [Fintype F]
variable (p : I → I → Prop) [DecidableRel p] {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

private def asCopy (q : Fin n → Fin n → Prop) [DecidableRel q] :
    (p ↪r q) ≃ ↥(copies (fun i j => decide (p i j)) q) where
  toFun e := ⟨fun i => e i,mem_copies.mpr ⟨e.injective,fun _ _ => decide_eq_decide.mpr e.map_rel_iff⟩⟩
  invFun a := ⟨⟨a.1,(mem_copies.mp a.2).1⟩,fun {i j} => decide_eq_decide.mp ((mem_copies.mp a.2).2 i j)⟩
  left_inv _ := rfl
  right_inv _ := rfl

def weight (cut : F → ℤ) (z : ℤ) : ℤ := ∏ j,(z-cut j)

theorem marked (deck : SameDeck r s k) (kn : k ≤ n) (u : I) (cut : F → ℤ)
    (budget : Fintype.card I + Fintype.card F ≤ k) :
    (∑ e : p ↪r r,weight cut (degreeCode r (e u))) =
      ∑ e : p ↪r s,weight cut (degreeCode s (e u)) := by
  classical
  have equiv (q : Fin n → Fin n → Prop) [DecidableRel q] :
      (∑ e : p ↪r q,weight cut (degreeCode q (e u))) =
      ∑ a ∈ copies (fun i j => decide (p i j)) q,weight cut (degreeCode q (a u)) := by
    let S := copies (fun i j => decide (p i j)) q
    calc
      _ = ∑ a : ↥S, weight cut (degreeCode q (a.1 u)) :=
        Fintype.sum_equiv (asCopy p q) _ (fun a => weight cut (degreeCode q (a.1 u))) (fun _ => rfl)
      _ = _ := sum_attach S (fun a => weight cut (degreeCode q (a u)))
  rw [equiv r,equiv s]
  exact rooted_factors deck kn (fun i j => decide (p i j)) (fun _ => u) cut budget

variable {c : Fin n → J}

/-- The global degree code of a point inside block j, with its two
external contributions supplied by the positions of the other blocks. -/
def shifted (c : Fin n → J) (j : J) (inn out : ℕ) : ℤ :=
  ((inn + lowerCount c j : ℕ) : ℤ) + ((out + upperCount c j : ℕ) : ℤ) * (n+1)

omit [Fintype J] in
theorem code_in_cell (ord : Ordered r c) {j : J} (v : Cell c j) :
    degreeCode r v.1 = shifted c j (inDeg (localRel r c j) v) (outDeg (localRel r c j) v) := by
  rw [degreeCode,shifted,(margins ord v).1,(margins ord v).2]

def part (q : Fin n → Fin n → Prop) [DecidableRel q] (c : Fin n → J) (j : J) (u : I)
    (cut : F → ℤ) : ℤ :=
  ∑ e : p ↪r localRel q c j, weight cut (degreeCode q (e u).1)

omit [DecidableRel p] in
theorem by_parts (ord : Ordered r c) (conn : Connected (incomparable p)) (u : I) (cut : F → ℤ) :
    (∑ e : p ↪r r,weight cut (degreeCode r (e u))) = ∑ j, part p r c j u cut := by
  let f := embeddings ord conn u
  calc
    _ = ∑ e : Σ j,p ↪r localRel r c j,weight cut (degreeCode r (e.2 u).1) :=
      Fintype.sum_equiv f _ _ fun _ => rfl
    _ = _ := Fintype.sum_sigma _

omit [Fintype J] [DecidableRel p] in
theorem part_congr (a : Ordered r c) (b : Ordered s c) {j : J}
    (g : localRel r c j ≃r localRel s c j) (u : I) (cut : F → ℤ) :
    part p r c j u cut = part p s c j u cut := by
  unfold part
  apply Fintype.sum_equiv ((RelIso.refl p).relEmbeddingCongr g)
  intro e
  change weight cut (degreeCode r (e u).1) = weight cut (degreeCode s (g (e u)).1)
  rw [code_in_cell a,code_in_cell b,inDeg_congr g,outDeg_congr g]

omit [Fintype J] [DecidableRel p] in
theorem part_empty {j : J} (small : Fintype.card (Cell c j) < Fintype.card I)
    (u : I) (cut : F → ℤ) : part p r c j u cut = 0 := by
  apply sum_eq_zero
  intro e _
  exact ((not_le_of_gt small) (Fintype.card_le_of_injective e e.injective)).elim

omit [Fintype J] in
theorem at_full (ord : Ordered r c) {j : J} (same : Fintype.card I=Fintype.card (Cell c j))
    (u : I) (e : p ↪r localRel r c j) :
    degreeCode r (e u).1 = shifted c j (inDeg p u) (outDeg p u) := by
  let g := RelIso.ofSurjective e ((Fintype.bijective_iff_injective_and_card e).mpr ⟨e.injective,same⟩).2
  rw [code_in_cell ord]
  change shifted c j (inDeg (localRel r c j) (g u)) (outDeg (localRel r c j) (g u)) = _
  rw [inDeg_congr g,outDeg_congr g]

omit [Fintype J] in
theorem part_full (ord : Ordered r c) {j : J} (same : Fintype.card I=Fintype.card (Cell c j))
    (u : I) (cut : F → ℤ) :
    part p r c j u cut =
      (Nat.card (p ↪r localRel r c j) : ℤ) * weight cut (shifted c j (inDeg p u) (outDeg p u)) := by
  rw [Nat.card_eq_fintype_card]
  simp only [part,at_full p ord same u,sum_const,card_univ,nsmul_eq_mul]

#print axioms marked
#print axioms by_parts

end
end ThreeProblems.Core.OrdinalBlocks
