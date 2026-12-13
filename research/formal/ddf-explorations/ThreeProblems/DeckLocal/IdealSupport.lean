import DeckLocal.IdealCapacity
import DeckLocal.IdealPalette

/-! Every exclusive predecessor's own principal ideal lies wholly in the
common part of the two incomparable ideals. -/

namespace DeckLocal.Ideal

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type} [Fintype α] {a b c d : α}

theorem common_palette (P : BoundedCausalSet α) [DecidableRel P.before]
    (sq : Crossing P.before a b c d) (comp : ComparableOutside P.before c d)
    {x : α} (hx : x∈exclusive P.before c d) :
    inDeg P.before x ∈ Finset.Icc 1 (shared P.before c d).card := by
  obtain ⟨xc,xd⟩ := mem_exclusive.mp hx
  have nc : x≠c := fun e => P.irrefl c (e ▸ xc)
  have nd : x≠d := fun e => (sq.target_apart P).2 (e ▸ xc)
  have nb : x≠P.bot := by
    intro eqn
    have db : d≠P.bot := fun e => (sq.target_apart P).2 (e ▸ P.bot_before c (e ▸ sq.cols))
    exact xd (eqn ▸ P.bot_before d db)
  refine Finset.mem_Icc.mpr ⟨?_,?_⟩
  · apply Finset.card_pos.mpr
    exact ⟨P.bot,Finset.mem_filter.mpr ⟨mem_univ _,P.bot_before x nb⟩⟩
  · apply Finset.card_le_card
    intro z hz
    have zx := (mem_filter.mp hz).2
    have zc := P.trans zx xc
    have zd : P.before z d := by
      rcases comp x nc nd d with one | two
      · exact (sq.bc (P.trans (one b sq.bd) xc)).elim
      · exact two z zx
    exact mem_filter.mpr ⟨mem_univ _,zc,zd⟩

theorem shared_comm (P : BoundedCausalSet α) [DecidableRel P.before] (c d : α) :
    shared P.before c d=shared P.before d c := by ext x; simp [shared,and_comm]

theorem common_palette_right (P : BoundedCausalSet α) [DecidableRel P.before]
    (sq : Crossing P.before a b c d) (comp : ComparableOutside P.before c d)
    {x : α} (hx : x∈exclusive P.before d c) :
    inDeg P.before x ∈ Finset.Icc 1 (shared P.before c d).card := by
  rw [shared_comm P c d]
  exact common_palette P sq.exchangeChains (fun y yd yc => comp y yc yd) hx

theorem common_capacity (P : BoundedCausalSet α) [DecidableRel P.before] (sq : Crossing P.before a b c d) :
    (exclusive P.before c d).card+(exclusive P.before d c).card+(shared P.before c d).card+3 ≤ Fintype.card α := by
  classical
  obtain ⟨cd,dc⟩ := sq.target_apart P
  have ct : c≠P.top := fun e => dc (e ▸ P.before_top d (e ▸ sq.cols.symm))
  have dt : d≠P.top := fun e => cd (e ▸ P.before_top c (e ▸ sq.cols))
  let A := exclusive P.before c d
  let B := exclusive P.before d c
  let C := shared P.before c d
  let K : Finset α := {c,d,P.top}
  have size : K.card=3 := by simp [K,sq.cols,ct,dt]
  have ab : Disjoint A B := disjoint_left.mpr (fun _ x y => (mem_exclusive.mp x).2 (mem_exclusive.mp y).1)
  have cs : Disjoint (A∪B) C := by
    apply disjoint_left.mpr
    intro x hab hc
    have both := (mem_filter.mp hc).2
    rcases mem_union.mp hab with ha|hb
    · exact (mem_exclusive.mp ha).2 both.2
    · exact (mem_exclusive.mp hb).2 both.1
  have off : Disjoint ((A∪B)∪C) K := by
    apply disjoint_left.mpr
    intro x h kx
    have anc : P.before x c ∨ P.before x d := by
      rcases mem_union.mp h with e|e
      · rcases mem_union.mp e with v|v
        · exact Or.inl (mem_exclusive.mp v).1
        · exact Or.inr (mem_exclusive.mp v).1
      · exact Or.inl (mem_filter.mp e).2.1
    simp only [K,mem_insert,mem_singleton] at kx
    rcases kx with rfl|rfl|rfl
    · exact anc.elim (P.irrefl _) cd
    · exact anc.elim dc (P.irrefl _)
    · exact anc.elim (fun h => P.asymm h (P.before_top c ct)) (fun h => P.asymm h (P.before_top d dt))
  have bound := card_le_univ (((A∪B)∪C)∪K)
  rw [card_union_of_disjoint off,card_union_of_disjoint cs,card_union_of_disjoint ab,size] at bound
  exact bound

#print axioms common_capacity
#print axioms common_palette

end DeckLocal.Ideal

