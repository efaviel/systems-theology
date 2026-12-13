import DeckLocal.EightAtSeventeenSeparateSmall
import DeckLocal.RigidCoreOrbit

/-! A connected, rigid component transversal lies in one summand. Repeated
marks in the same summand measure moments of its twin-class populations. -/

namespace DeckLocal.EightAtSeventeen.Separate

open Finset DeckLocal.RigidCore DeckLocal.Components
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I T A : Type}

def doubled (K : I → I → Prop) (u v : Bool × I) : Prop := u.1=v.1 ∧ K u.2 v.2

theorem has_neighbor [Fintype I] {K : I → I → Prop} (conn : Connected K)
    (large : 1 < Fintype.card I) (i : I) : ∃ j, K i j ∨ K j i := by
  classical
  let _ : Nontrivial I := Fintype.one_lt_card_iff_nontrivial.mp large
  obtain ⟨j,hj⟩ := exists_ne i
  by_contra! fail
  have obs := constant_connected conn (fun t => t=i) (fun x y h =>
    propext (iff_of_false (fun e => (fail y).1 (e ▸ h)) (fun e => (fail x).2 (e ▸ h)))) i j
  exact hj (Iff.of_eq obs |>.mp rfl)

private theorem labels [Fintype I] {K : I → I → Prop} {r : A → A → Prop}
    (conn : Connected K) (neighbor : ∀ i, ∃ j, K i j ∨ K j i) (free : TwinFree K) (rigid : Rigid K)
    (c : A → Bool × I) (pull : ∀ x y, r x y ↔ doubled K (c x) (c y)) (tag : T → I)
    (f : Strong (marked K tag) r) : ∃ b, ∀ z, c (f.val z) = (b,port tag z) := by
  obtain ⟨i₀⟩ := conn.1
  let d := fun z => (c (f.val z)).1
  have copy (z u) : doubled K (c (f.val z)) (c (f.val u)) ↔ K (port tag z) (port tag u) :=
    (pull _ _).symm.trans (f.property z u)
  have core (i : I) : d (.inl i) = d (.inl i₀) := constant_connected conn (fun j => d (.inl j))
    (fun i j h => ((copy (.inl i) (.inl j)).mpr h).1) i i₀
  have branch : ∀ z : I ⊕ T, d z = d (.inl i₀) := by
    rintro (i|t)
    · exact core i
    · obtain ⟨j,h|h⟩ := neighbor (tag t)
      · exact ((copy (.inr t) (.inl j)).mpr h).1.trans (core j)
      · exact ((copy (.inl j) (.inr t)).mpr h).1.symm.trans (core j)
  have adj (z u) : K (c (f.val z)).2 (c (f.val u)).2 ↔ K (port tag z) (port tag u) :=
    ⟨fun h => (copy z u).mp ⟨(branch z).trans (branch u).symm,h⟩,fun h => ((copy z u).mpr h).2⟩
  refine ⟨d (.inl i₀),fun z => Prod.ext (branch z) ?_⟩
  exact copy_colors (r:=K) free rigid id (fun _ _ => Iff.rfl) (port tag)
    (fun i => ⟨.inl i,rfl⟩) (fun w => (c (f.val w)).2) adj z

private noncomputable def componentEquiv [Fintype I] {K : I → I → Prop} {r : A → A → Prop}
    (conn : Connected K) (neighbor : ∀ i, ∃ j, K i j ∨ K j i) (free : TwinFree K) (rigid : Rigid K)
    (c : A → Bool × I) (pull : ∀ x y, r x y ↔ doubled K (c x) (c y)) (tag : T → I) :
    (Σ b : Bool, ∀ z : I ⊕ T, {x : A // c x = (b,port tag z)}) ≃ Strong (marked K tag) r := by
  let build (u : Σ b : Bool, ∀ z : I ⊕ T, {x : A // c x = (b,port tag z)}) : Strong (marked K tag) r :=
    ⟨fun z => (u.2 z).val,fun z v => (pull _ _).trans (by
      rw [(u.2 z).property,(u.2 v).property]
      exact ⟨And.right,fun h => ⟨rfl,h⟩⟩)⟩
  apply Equiv.ofBijective build
  constructor
  · rintro ⟨b,p⟩ ⟨u,q⟩ same
    have observed (z : I ⊕ T) : (p z).val = (q z).val := congrFun (congrArg Subtype.val same) z
    obtain ⟨i⟩ := conn.1
    have eq : b=u := congrArg Prod.fst ((p (.inl i)).property.symm.trans
      ((congrArg c (observed (.inl i))).trans (q (.inl i)).property))
    subst u
    exact congrArg (Sigma.mk b) (funext fun z => Subtype.ext (observed z))
  · intro f
    obtain ⟨b,lb⟩ := labels conn neighbor free rigid c pull tag f
    exact ⟨⟨b,fun z => ⟨f.val z,lb z⟩⟩,rfl⟩

theorem connected_marked_count [Fintype I] [Fintype T] [Finite A] {K : I → I → Prop} {r : A → A → Prop}
    (conn : Connected K) (neighbor : ∀ i, ∃ j, K i j ∨ K j i) (free : TwinFree K) (rigid : Rigid K)
    (c : A → Bool × I) (pull : ∀ x y, r x y ↔ doubled K (c x) (c y)) (tag : T → I) :
    strongCount (marked K tag) r =
      ∑ b : Bool, (∏ i, fiberSize c (b,i)) * ∏ t, fiberSize c (b,tag t) := by
  rw [strongCount,Nat.card_congr (componentEquiv conn neighbor free rigid c pull tag).symm,Nat.card_sigma]
  apply sum_congr rfl
  intro b _
  rw [Nat.card_pi,Fintype.prod_sum_type]
  rfl

theorem doubled_moment {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (budget : k ≤ n) [Fintype I] {K : I → I → Prop}
    (conn : Connected K) (neighbor : ∀ i, ∃ j, K i j ∨ K j i) (free : TwinFree K) (rigid : Rigid K)
    (c d : Fin n → Bool × I) (pr : ∀ x y, r x y ↔ doubled K (c x) (c y))
    (ps : ∀ x y, s x y ↔ doubled K (d x) (d y)) (i j : I) (p q : ℕ)
    (size : Fintype.card I + p + q ≤ k) :
    (∑ b : Bool, (∏ u, fiberSize c (b,u)) * (fiberSize c (b,i))^p * (fiberSize c (b,j))^q) =
      ∑ b : Bool, (∏ u, fiberSize d (b,u)) * (fiberSize d (b,i))^p * (fiberSize d (b,j))^q := by
  classical
  let tag : Fin p ⊕ Fin q → I := Sum.elim (fun _ => i) (fun _ => j)
  have eq := strongCount_eq deck budget (marked K tag) (by
    rw [Fintype.card_sum,Fintype.card_sum,Fintype.card_fin,Fintype.card_fin]; omega)
  rw [connected_marked_count conn neighbor free rigid c pr tag,connected_marked_count conn neighbor free rigid d ps tag] at eq
  simpa only [Fintype.prod_sum_type,tag,Sum.elim_inl,Sum.elim_inr,prod_const,card_univ,Fintype.card_fin,mul_assoc] using eq

#print axioms doubled_moment

end DeckLocal.EightAtSeventeen.Separate
