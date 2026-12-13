import Mathlib.Tactic
import Mathlib.Order.RelIso.Basic
import Mathlib.Data.ZMod.Defs

/-! Affine reversal on a punctured three-rank order over the group of
order five. The finite geometry check ranges only over pairs of subsets
of the five-element group. -/

namespace DeckFork.SeventeenAnchor.Cyclic
open Finset
open scoped Fin.CommRing

abbrev G := Fin 5
abbrev Carrier := G ⊕ (Fin 4 ⊕ G)

def Raw (S T U : Finset G) : Carrier → Carrier → Prop
  | .inl i,.inr (.inl j) => j.succ-i∈S
  | .inr (.inl j),.inr (.inr l) => l-j.succ∈T
  | .inl i,.inr (.inr l) => l-i∈U
  | _,_ => False

instance (S T U : Finset G) : DecidableRel (Raw S T U) := by
  rintro (i|j|l) (i'|j'|l') <;> unfold Raw <;> infer_instance

def HasSum (S T : Finset G) (z : G) := ∃ i : G,i∈S ∧ z-i∈T
instance (S T : Finset G) (z : G) : Decidable (HasSum S T z) := inferInstanceAs (Decidable (∃ i : G,i∈S ∧ z-i∈T))

def Carries (S T : Finset G) (c k : G) := ∀ i : G,i∈S ↔ c+k*i∈T
instance (S T : Finset G) (c k : G) : Decidable (Carries S T c k) := inferInstanceAs (Decidable (∀ i : G,i∈S ↔ c+k*i∈T))

def Thin (S T : Finset G) := ∀ x y : G,¬HasSum S T x → ¬HasSum S T y → x=y
instance (S T : Finset G) : Decidable (Thin S T) := inferInstanceAs (Decidable (∀ x y : G,¬_ → ¬_ → x=y))

set_option maxHeartbeats 2000000 in
/-- Equal-sized shift sets exchange by the same affine multiplier. Either
the shift sets are translates, or their sumset misses at most one point.
There are 32 subsets of the group. -/
theorem shift_geometry : ∀ S T : Finset G,S.card=T.card →
    ∃ k a b : G,k≠0 ∧ Carries S T a k ∧ Carries T S b k ∧ ((k=1 ∧ a+b=0) ∨ Thin S T) := by
  decide +kernel

private theorem affine_injective : ∀ k : G,k≠0 → ∀ c x y : G,c+k*x=c+k*y → x=y := by decide +kernel
private theorem negative_injective : ∀ k : G,k≠0 → ∀ c x y : G,c-k*x=c-k*y → x=y := by decide +kernel
private theorem keeps_mid : ∀ k : G,k≠0 → ∀ j : Fin 4,-(k*j.succ)≠0 := by decide +kernel

private theorem closed_iff {A : Type} [Finite A] {f : A → A} (inj : Function.Injective f)
    (C : A → Prop) (closed : ∀ x,C x → C (f x)) (x : A) : C (f x) ↔ C x := by
  let h (v : Subtype C) : Subtype C := ⟨f v.val,closed v.val v.property⟩
  have one : Function.Injective h := fun a b e => Subtype.ext (inj (congrArg Subtype.val e))
  refine ⟨fun hx => ?_,closed x⟩
  obtain ⟨z,hz⟩ := (Finite.injective_iff_surjective.1 one) ⟨f x,hx⟩
  have same := inj (show f z.val=f x from congrArg Subtype.val hz)
  exact same ▸ z.property

private theorem outer {S T U : Finset G} {k a b : G} (hk : k≠0) (st : Carries S T a k)
    (ts : Carries T S b k) (extra : (k=1 ∧ a+b=0) ∨ Thin S T)
    (trans : ∀ z,HasSum S T z → z∈U) : Carries U U (a+b) k := by
  rcases extra with ⟨rfl,zero⟩|thin
  · intro x
    rw [zero,one_mul,zero_add]
  intro x
  symm
  apply closed_iff (fun {_ _} => affine_injective k hk (a+b) _ _) (fun y => y∈U) _ x
  intro y hy
  by_cases full : ∀z,z∈U
  · exact full _
  obtain ⟨miss,hm⟩ := not_forall.mp full
  have has : HasSum S T y := by
    by_contra no
    have same := thin y miss no (fun v => hm (trans miss v))
    exact hm (same ▸ hy)
  obtain ⟨i,si,ti⟩ := has
  apply trans
  refine ⟨b+k*(y-i),(ts _).1 ti,?_⟩
  have eq : a+b+k*y-(b+k*(y-i))=a+k*i := by ring
  rw [eq]
  exact (st i).1 si

private def middle (k : G) (hk : k≠0) (j : Fin 4) : Fin 4 :=
  (-(k*j.succ)).pred (keeps_mid k hk j)

private theorem middle_succ (k : G) (hk : k≠0) (j : Fin 4) : (middle k hk j).succ= -(k*j.succ) :=
  Fin.succ_pred _ _

private def reflect (k a b : G) (hk : k≠0) : Carrier → Carrier
  | .inl i => .inr (.inr (a-k*i))
  | .inr (.inl j) => .inr (.inl (middle k hk j))
  | .inr (.inr l) => .inl (-b-k*l)

private theorem reflect_inj (k a b : G) (hk : k≠0) : Function.Injective (reflect k a b hk) := by
  rintro (i|j|l) (i'|j'|l') h <;> simp only [reflect,Sum.inl.injEq,Sum.inr.injEq,reduceCtorEq] at h ⊢
  · exact negative_injective k hk a _ _ h
  · apply Fin.succ_injective
    have h' := congrArg Fin.succ h
    rw [middle_succ,middle_succ] at h'
    exact negative_injective k hk 0 _ _ (by simpa using h')
  · exact negative_injective k hk (-b) _ _ h

/-- Removing the zero-index middle point preserves an anti-isomorphism for
every transitive choice of outer shifts when the two other shift counts agree. -/
theorem reversal {S T U : Finset G} (eq : S.card=T.card) (trans : ∀ z,HasSum S T z → z∈U) :
    Nonempty (Raw S T U ≃r (fun x y => Raw S T U y x)) := by
  obtain ⟨k,a,b,hk,st,ts,rest⟩ := shift_geometry S T eq
  have uu := outer hk st ts rest trans
  let e := Equiv.ofBijective (reflect k a b hk) (Finite.injective_iff_bijective.1 (reflect_inj k a b hk))
  refine ⟨{toEquiv := e,map_rel_iff' := ?_}⟩
  intro x y
  change Raw S T U (reflect k a b hk y) (reflect k a b hk x) ↔ Raw S T U x y
  rcases x with i|j|l <;> rcases y with i'|j'|l' <;> simp only [reflect,Raw,middle_succ]
  · rw [show a-k*i- -(k*j'.succ)=a+k*(j'.succ-i) by ring]
    exact (st _).symm
  · rw [show a-k*i-(-b-k*l')=a+b+k*(l'-i) by ring]
    exact (uu _).symm
  · rw [show -(k*j.succ)-(-b-k*l')=b+k*(l'-j.succ) by ring]
    exact (ts _).symm

#print axioms shift_geometry
#print axioms reversal
end DeckFork.SeventeenAnchor.Cyclic

