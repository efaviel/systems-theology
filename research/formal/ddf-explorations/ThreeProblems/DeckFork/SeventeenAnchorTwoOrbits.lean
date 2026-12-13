import Mathlib.Tactic
import Mathlib.Order.RelIso.Basic

/-! Any finite strict order on two regular orbits of the same abelian
translation action is self-dual. This includes two cyclic seven-orbits on
fourteen points and requires no deck hypothesis. -/

namespace DeckFork.SeventeenAnchor.TwoOrbits
open Finset

theorem incomparable_image {V : Type} [Fintype V] {r : V→V→Prop}
    (irr : ∀x,¬r x x) (tr : ∀{x y z},r x y → r y z → r x z)
    (e : r ≃r r) (x : V) : ¬r x (e x) := by
  classical
  intro edge
  let U (v : V) := univ.filter (r v)
  have equal : (U x).map e.toEmbedding=U (e x) := by
    ext y
    obtain ⟨z,rfl⟩ := e.surjective y
    constructor
    · intro hz
      obtain ⟨w,hw,eq⟩ := mem_map.1 hz
      have same : w=z := e.injective eq
      subst w
      exact mem_filter.2 ⟨mem_univ _,e.map_rel_iff.2 (mem_filter.1 hw).2⟩
    · intro hz
      exact mem_map_of_mem e.toEmbedding (mem_filter.2 ⟨mem_univ _,e.map_rel_iff.1 (mem_filter.1 hz).2⟩)
  have eqSize : (U (e x)).card=(U x).card := by rw [←equal,card_map]
  have sub : U (e x) ⊆ U x := by
    intro z hz
    exact mem_filter.2 ⟨mem_univ _,tr edge (mem_filter.1 hz).2⟩
  have eq := eq_of_subset_of_card_le sub eqSize.ge
  have yes : e x∈U x := mem_filter.2 ⟨mem_univ _,edge⟩
  have bad := mem_filter.1 (show e x∈U (e x) by rwa [eq])
  exact irr _ bad.2

variable {G : Type} [AddCommGroup G] [Fintype G]
abbrev Carrier (G : Type) := Bool × G

private def translate (a : G) : Equiv.Perm (Carrier G) where
  toFun x := (x.1,x.2+a)
  invFun x := (x.1,x.2-a)
  left_inv x := by simp
  right_inv x := by simp

def TranslationInvariant (r : Carrier G→Carrier G→Prop) :=
  ∀ b i d j a,r (b,i+a) (d,j+a) ↔ r (b,i) (d,j)

private def reflection : Equiv.Perm (Carrier G) where
  toFun x := (!x.1,-x.2)
  invFun x := (!x.1,-x.2)
  left_inv x := by simp
  right_inv x := by simp

/-- The reversal sends the first point with index i to the second with
index -i and conversely. Within each orbit comparability is impossible. -/
theorem self_dual {r : Carrier G→Carrier G→Prop} (irr : ∀x,¬r x x)
    (tr : ∀{x y z},r x y → r y z → r x z) (invariant : TranslationInvariant r) :
    Nonempty (r ≃r (fun x y => r y x)) := by
  have none (b : Bool) (i j : G) : ¬r (b,i) (b,j) := by
    let a := j-i
    let e : r ≃r r := ⟨translate a,fun {_ _} => invariant _ _ _ _ a⟩
    have h := incomparable_image irr tr e (b,i)
    simpa [e,translate,a] using h
  have swap (b d : Bool) (i j : G) : r (b,-j) (d,-i) ↔ r (b,i) (d,j) := by
    have first : i+ -(i+j)= -j := by abel
    have second : j+ -(i+j)= -i := by abel
    simpa only [first,second] using invariant b i d j (-(i+j))
  refine ⟨⟨reflection,?_⟩⟩
  rintro ⟨b,i⟩ ⟨d,j⟩
  change r (!d,-j) (!b,-i) ↔ r (b,i) (d,j)
  cases b <;> cases d
  · exact iff_of_false (none true _ _) (none false _ _)
  · exact swap false true _ _
  · exact swap true false _ _
  · exact iff_of_false (none false _ _) (none true _ _)

#print axioms self_dual
end DeckFork.SeventeenAnchor.TwoOrbits

