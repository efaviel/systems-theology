import FCDual.Masks
import FCStructure.CommonLift

/-! Identification of the twelve labelled masks with the four old claw
triples, each joined to an arbitrary one of three common satellites. -/

namespace ThreeProblems.FCRectangles.ClawShape

open ThreeProblems.FCDual
open FCStructure.CommonLift
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

def old : List Nat := [7,25,98,388]
def blocks : List Nat := [519,1031,2055,537,1049,2073,610,1122,2146,900,1412,2436]
def split : Fin 12 ≃ Fin 9 ⊕ Fin 3 := (@finSumFinEquiv 9 3).symm

private theorem shapes : blocks.all (fun a => old.any (fun g =>
    (List.finRange 3).any fun y =>
      decide ((maskSet 12 a).map split.toEmbedding = (maskSet 9 g).disjSum {y}))) = true := by
  decide +kernel

theorem three {γ : Type} [Fintype γ] [DecidableEq γ]
    (fc : ¬HasDeficientExtension (maskFamily 12 blocks))
    (e : Fin 9 ⊕ Fin 3 ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ maskFamily 9 old, ∀ y : Fin 3, (E.disjSum {y}).map e ∈ G) :
    ¬PoonenNonFC G := by
  have base : ¬PoonenNonFC (maskFamily 12 blocks) := fun bad =>
    fc ((deficient_extension_iff_strict_separator _).mpr ((poonen_nonFC_iff_strict_separator _).mp bad))
  refine embed_FC base (split.toEmbedding.trans e) ?_
  intro E hE
  obtain ⟨a,ha,rfl⟩ := mem_maskFamily.mp hE
  obtain ⟨g,hg,yg⟩ := List.any_eq_true.mp (List.all_eq_true.mp shapes a ha)
  obtain ⟨y,_,hy⟩ := List.any_eq_true.mp yg
  rw [←Finset.map_map,of_decide_eq_true hy]
  exact copies _ (mem_maskFamily.mpr ⟨g,hg,rfl⟩) y

theorem atLeastThree {γ : Type} [Fintype γ] [DecidableEq γ] {t : Nat} (ht : 3 ≤ t)
    (fc : ¬HasDeficientExtension (maskFamily 12 blocks))
    (e : Fin 9 ⊕ Fin t ↪ γ) (G : Family γ)
    (copies : ∀ E ∈ maskFamily 9 old, ∀ y : Fin t, (E.disjSum {y}).map e ∈ G) :
    ¬PoonenNonFC G := by
  let f := Function.Embedding.sumMap (Function.Embedding.refl (Fin 9)) (Fin.castLEEmb ht)
  apply three fc (f.trans e) G
  intro E hE y
  have eq : (E.disjSum {y}).map f = E.disjSum {Fin.castLE ht y} := by
    ext z
    rcases z with z | z
    · simp [f,Finset.mem_map,Sum.exists]
    · simp [f,Finset.mem_map,Sum.exists]
      exact eq_comm
  rw [←Finset.map_map,eq]
  exact copies E hE (Fin.castLE ht y)

#print axioms atLeastThree

end ThreeProblems.FCRectangles.ClawShape
