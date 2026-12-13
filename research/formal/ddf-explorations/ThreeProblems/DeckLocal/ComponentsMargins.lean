import DeckLocal.Components
import DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

/-! Joint degrees of the two parts of an ordinal or parallel sum. -/

namespace DeckLocal.Components

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open scoped Classical

variable {A B : Type} [Fintype A] [Fintype B]

theorem filter_sum_card (p : A ⊕ B → Prop) [DecidablePred p] :
    (univ.filter p).card=(univ.filter fun x : A => p (.inl x)).card+
      (univ.filter fun x : B => p (.inr x)).card := by
  classical
  have h : univ.filter p = (univ.filter fun x : A => p (.inl x)).disjSum
      (univ.filter fun x : B => p (.inr x)) := by
    ext x
    cases x <;> simp
  rw [h,card_disjSum]

theorem filter_card_irrel {T : Type} (U : Finset T) (p : T → Prop) (d e : DecidablePred p) :
    (@Finset.filter T p d U).card=(@Finset.filter T p e U).card := by
  rw [Subsingleton.elim d e]

theorem out_left (lr rl : Prop) (r : A → A → Prop) (s : B → B → Prop)
    [DecidableRel r] [DecidableRel s] (x : A) :
    outDeg (join lr rl r s) (.inl x)=outDeg r x+(if lr then Fintype.card B else 0) := by
  classical
  unfold outDeg
  rw [filter_sum_card]
  by_cases h : lr <;> simp [join,h] <;> exact filter_card_irrel _ _ _ _

theorem out_right (lr rl : Prop) (r : A → A → Prop) (s : B → B → Prop)
    [DecidableRel r] [DecidableRel s] (x : B) :
    outDeg (join lr rl r s) (.inr x)=(if rl then Fintype.card A else 0)+outDeg s x := by
  classical
  unfold outDeg
  rw [filter_sum_card]
  by_cases h : rl <;> simp [join,h] <;> exact filter_card_irrel _ _ _ _

theorem in_left (lr rl : Prop) (r : A → A → Prop) (s : B → B → Prop)
    [DecidableRel r] [DecidableRel s] (x : A) :
    inDeg (join lr rl r s) (.inl x)=inDeg r x+(if rl then Fintype.card B else 0) := by
  classical
  unfold inDeg
  rw [filter_sum_card]
  by_cases h : rl <;> simp [join,h] <;> exact filter_card_irrel _ _ _ _

theorem in_right (lr rl : Prop) (r : A → A → Prop) (s : B → B → Prop)
    [DecidableRel r] [DecidableRel s] (x : B) :
    inDeg (join lr rl r s) (.inr x)=(if lr then Fintype.card A else 0)+inDeg s x := by
  classical
  unfold inDeg
  rw [filter_sum_card]
  by_cases h : lr <;> simp [join,h] <;> exact filter_card_irrel _ _ _ _

#print axioms out_left
#print axioms in_right

end DeckLocal.Components
