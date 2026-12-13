import FastQuotient.HeightTwo
import Core.TwoByTwoPresentation

/-! Reversal of a deck reverses every twin quotient that fits on one
card. A nonisolated height-two quotient then has equally large ranks. -/

namespace ThreeProblems.Core.QuotientReversal

open DeckLocal DeckLocal.RigidCore FastQuotient
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical
noncomputable section

theorem quotient_reverses {n k : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) k) (fit : k ≤ n) (small : Fintype.card (Classes r) ≤ k) :
    Nonempty (quotientRel r ≃r flipRel (quotientRel r)) := by
  classical
  let H := quotientRel r
  obtain ⟨u,hu⟩ := (local_transfer_iff deck fit small H).mp
    ⟨(representatives r).toEmbedding,fun _ _ => Iff.rfl⟩
  let f := classOf r ∘ u
  have rev (i j) : H (f j) (f i) ↔ H i j := (quotient_pull r (u j) (u i)).trans (hu i j)
  have inj : Function.Injective f := by
    intro i j eq
    apply quotient_twinFree r
    funext z
    apply Prod.ext
    · apply propext
      change H i z ↔ H j z
      rw [←rev i z,←rev j z,eq]
    · apply propext
      change H z i ↔ H z j
      rw [←rev z i,←rev z j,eq]
  let e := Equiv.ofBijective f ((Finite.injective_iff_bijective).mp inj)
  exact ⟨⟨e,fun {_ _} => rev _ _⟩⟩

theorem ranks {V : Type*} [Fintype V] {r : V → V → Prop} (flat : HeightTwo r) (live : NoIsolate r)
    (e : r ≃r flipRel r) : Even (Fintype.card V) := by
  classical
  let L (x : V) := ∃ y,r x y
  have swap (x : V) : L x ↔ ¬L (e x) := by
    constructor
    · rintro ⟨y,xy⟩ ⟨z,ez⟩
      exact flat (show r (e y) (e x) from e.map_rel_iff.mpr xy) ez
    · intro stopped
      by_contra no
      obtain ⟨y,h⟩ := live x
      have yx := h.resolve_left (fun xy => no ⟨y,xy⟩)
      exact stopped ⟨e y,e.map_rel_iff.mpr yx⟩
  let f : {x // L x} ≃ {x // ¬L x} := e.toEquiv.subtypeEquiv swap
  have sizes := Fintype.card_congr (Equiv.sumCompl L)
  rw [Fintype.card_sum,← Fintype.card_congr f] at sizes
  exact ⟨_,sizes.symm⟩

theorem even_classes {n k : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) k) (fit : k ≤ n) (small : Fintype.card (Classes r) ≤ k)
    (flat : HeightTwo r) (live : NoIsolate r) : Even (Fintype.card (Classes r)) := by
  obtain ⟨e⟩ := quotient_reverses deck fit small
  apply ranks (r:=quotientRel r) _ _ e
  · exact @fun x y z xy yz => flat (show r (representative r x) (representative r y) from xy) yz
  · intro i
    obtain ⟨x,rfl⟩ := class_onto r i
    obtain ⟨y,xy⟩ := live x
    exact ⟨classOf r y,xy.imp (quotient_pull r x y).mpr (quotient_pull r y x).mpr⟩

theorem no_nine {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) 9) (fit : 9 ≤ n) (flat : HeightTwo r) (live : NoIsolate r) :
    Fintype.card (Classes r)≠9 := by
  intro nine
  have parity := even_classes deck fit nine.le flat live
  rw [nine] at parity
  exact (by decide : ¬Even 9) parity

theorem eight_or_ten {n : ℕ} {r : Fin n → Fin n → Prop} [DecidableRel r]
    (deck : SameDeck r (flipRel r) 9) (fit : 9 ≤ n) (flat : HeightTwo r) (live : NoIsolate r)
    (apart : ¬Nonempty (r ≃r flipRel r)) :
    Fintype.card (Classes r)=8 ∨ 10 ≤ Fintype.card (Classes r) := by
  have low : ¬Fintype.card (Classes r) ≤ 7 := fun h => apart
    (seven_class_nine deck fit (fun _ ex => flat ex ex) (fun a b => (flat a b).elim) h)
  have odd := no_nine deck fit flat live
  omega

#print axioms eight_or_ten
#print axioms quotient_reverses
#print axioms even_classes
#print axioms no_nine

end
end ThreeProblems.Core.QuotientReversal
