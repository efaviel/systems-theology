import DeckLocal.ComponentsDeck
import DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

/-! All chain and antichain embedding counts, including the unobserved full card. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I A B C : Type}

def Dense (r : A → A → Prop) := ∀ x y, x≠y → r x y ∨ r y x
def Flat (r : A → A → Prop) := ∀ x y, ¬r x y
def Homogeneous (r : A → A → Prop) := Dense r ∨ Flat r

theorem homogeneous_restrict {r : A → A → Prop} (h : Homogeneous r) (S : Set A) :
    Homogeneous (Components.restrict r S) := by
  rcases h with h|h
  · exact Or.inl fun x y ne => h x.val y.val (fun eq => ne (Subtype.ext eq))
  · exact Or.inr fun x y => h x.val y.val

private theorem homogeneous_target {r : A → A → Prop} {s : B → B → Prop}
    (f : r ≃r s) (h : Homogeneous r) : Homogeneous s := by
  rcases h with h|h
  · left
    intro x y ne
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    exact (h x y (fun e => ne (congrArg f e))).imp f.map_rel_iff.mpr f.map_rel_iff.mpr
  · right
    intro x y
    obtain ⟨x,rfl⟩ := f.surjective x
    obtain ⟨y,rfl⟩ := f.surjective y
    exact fun e => h x y (f.map_rel_iff.mp e)

private theorem dense_iso {n : ℕ} (P : CausalSet (Fin n)) (h : Dense P.before) :
    Nonempty (P.before ≃r (fun x y : Fin n => x<y)) := by
  obtain ⟨r,upper,_,⟨e⟩⟩ := exists_upperTriangular_iso (Fintype.card_fin n) P
  refine ⟨⟨e.toEquiv,?_⟩⟩
  intro x y
  constructor
  · intro lt
    rcases h x y (fun eq => lt.ne (congrArg e eq)) with xy|yx
    · exact xy
    · exact (lt.asymm (upper _ _ (e.map_rel_iff.mpr yx))).elim
  · exact fun xy => upper _ _ (e.map_rel_iff.mpr xy)

private theorem compare_pair {n k : ℕ} {r s : Fin n → Fin n → Prop}
    [DecidableRel r] [DecidableRel s] (deck : SameDeck r s k) (hk : 2 ≤ k) (cap : k ≤ n) (x y : Fin n) :
    ∃ u v, (u=v ↔ x=y) ∧ (r u v ↔ s x y) ∧ (r v u ↔ s y x) := by
  let V : Finset (Fin n) := {x,y}
  have rev := sameDeck_of_induced (induced_of_sameDeck deck).symm
  obtain ⟨e,he⟩ := DeckLocal.local_transfer rev cap V (Finset.card_le_two.trans hk)
  let a : V := ⟨x,by simp [V]⟩
  let b : V := ⟨y,by simp [V]⟩
  exact ⟨e a,e b,⟨fun eq => congrArg Subtype.val (e.injective eq),fun eq => congrArg e (Subtype.ext eq)⟩,
    he a b,he b a⟩

theorem iso_of_homogeneous_source {k n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before]
    [DecidableRel Q.before] (deck : SameDeck P.before Q.before k) (hk : 2 ≤ k) (cap : k ≤ n)
    (hom : Homogeneous P.before) : Nonempty (P.before ≃r Q.before) := by
  rcases hom with dense|flat
  · have total : Dense Q.before := by
      intro x y ne
      obtain ⟨u,v,eq,uv,vu⟩ := compare_pair deck hk cap x y
      exact (dense u v (fun e => ne (eq.mp e))).imp uv.mp vu.mp
    obtain ⟨e⟩ := dense_iso P dense
    obtain ⟨f⟩ := dense_iso Q total
    exact ⟨e.trans f.symm⟩
  · have none : Flat Q.before := by
      intro x y rel
      obtain ⟨u,v,_,uv,_⟩ := compare_pair deck hk cap x y
      exact flat u v (uv.mpr rel)
    exact ⟨⟨Equiv.refl _,fun {x y} => ⟨fun h => (none x y h).elim,fun h => (flat x y h).elim⟩⟩⟩

def HomogeneousCounts (r : A → A → Prop) (s : B → B → Prop) : Prop :=
  ∀ (I : Type) [Fintype I] (p : I → I → Prop), Homogeneous p →
    Nat.card (p ↪r r) = Nat.card (p ↪r s)

theorem homogeneousCounts_of_vertex_deck {k : ℕ} (hk : 2 ≤ k) (P Q : CausalSet (Fin (k+1)))
    [DecidableRel P.before] [DecidableRel Q.before] (deck : SameDeck P.before Q.before k) :
    HomogeneousCounts P.before Q.before := by
  classical
  by_cases iso : Nonempty (P.before ≃r Q.before)
  · obtain ⟨e⟩ := iso
    exact fun _ _ p _ => Nat.card_congr ((RelIso.refl p).relEmbeddingCongr e)
  intro I inst p hp
  by_cases fits : Fintype.card I ≤ k
  · exact DeckLocal.patternCount_eq deck (by omega) p fits
  have zero (R S : CausalSet (Fin (k+1))) [DecidableRel R.before] [DecidableRel S.before]
      (d : SameDeck R.before S.before k) (ne : ¬Nonempty (R.before ≃r S.before)) :
      Nat.card (p ↪r R.before)=0 := by
    apply Nat.card_eq_zero.mpr
    left
    refine ⟨fun f => ?_⟩
    have le := Fintype.card_le_of_injective f f.injective
    simp only [Fintype.card_fin] at le
    have eq : Fintype.card I=Fintype.card (Fin (k+1)) := by rw [Fintype.card_fin]; omega
    let e := RelIso.ofSurjective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨f.injective,eq⟩).2
    exact ne (iso_of_homogeneous_source R S d hk (by omega) (homogeneous_target e hp))
  rw [zero P Q deck iso,zero Q P (sameDeck_of_induced (induced_of_sameDeck deck).symm)
    (fun ⟨e⟩ => iso ⟨e.symm⟩)]

/-- A shared uniformly attached factor preserves every homogeneous-pattern
count, including sizes above the deck budget. -/
theorem homogeneous_join [Finite A] [Finite B] [Finite C] {r : B → B → Prop} {s : C → C → Prop}
    (h : HomogeneousCounts r s) (a : A → A → Prop) (lr rl : Prop) :
    HomogeneousCounts (Components.join lr rl a r) (Components.join lr rl a s) := by
  classical
  intro I inst p hp
  rw [Components.card_join,Components.card_join]
  apply Finset.sum_congr rfl
  intro U _
  exact congrArg (Components.coefficient lr rl p a U * ·)
    (h _ _ (homogeneous_restrict hp Uᶜ))

#print axioms homogeneousCounts_of_vertex_deck

end DeckLocal.Deletion
