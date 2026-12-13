import DeckLocal.SeventeenDisconnectedChainFactor
import DeckLocal.SeventeenDisconnectedForkTransfer
import DeckFour.Coverage

/-! The connected three-vertex possibilities and the transport of a
common parallel factor through arbitrary changes of labels. -/

namespace DeckLocal.Seventeen

open Finset DeckLocal.CoreBound DeckLocal.Components
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {I J A B : Type}

def Common (r : I → I → Prop) (s : J → J → Prop) := ∃ S T,S.Nonempty ∧
  matchesCut False False r S ∧ matchesCut False False s T ∧ Nonempty (restrict r S ≃r restrict s T)

theorem common_chart {r : I → I → Prop} {s : J → J → Prop} {p : A → A → Prop} {q : B → B → Prop}
    (e : r ≃r p) (g : s ≃r q) (h : Common r s) : Common p q := by
  obtain ⟨S,T,non,c,d,⟨f⟩⟩ := h
  exact ⟨_,_,non.image e,chart_cut e c,chart_cut g d,⟨(imageChart e S).symm.trans (f.trans (imageChart g T))⟩⟩

theorem common_symm {r : I → I → Prop} {s : J → J → Prop} (h : Common r s) : Common s r := by
  obtain ⟨S,T,⟨x,hx⟩,c,d,⟨f⟩⟩ := h
  exact ⟨T,S,⟨(f ⟨x,hx⟩).val,(f ⟨x,hx⟩).2⟩,d,c,⟨f.symm⟩⟩

theorem cut_flip {r : I → I → Prop} {S : Set I} (c : matchesCut False False r S) : matchesCut False False (flipRel r) S :=
  fun x hx y hy => ⟨(c x hx y hy).2,(c x hx y hy).1⟩

theorem common_flip {r : I → I → Prop} {s : J → J → Prop} (h : Common r s) : Common (flipRel r) (flipRel s) := by
  obtain ⟨S,T,non,c,d,⟨f⟩⟩ := h
  exact ⟨S,T,non,cut_flip c,cut_flip d,⟨relIsoFlip f⟩⟩

theorem reverse_profile {n : ℕ} (P Q : CausalSet (Fin n)) [DecidableRel P.before] [DecidableRel Q.before]
    (h : degreeProfile P.before=degreeProfile Q.before) :
    degreeProfile (reversePoset P).before=degreeProfile (reversePoset Q).before := by
  change degreeProfile (flipRel P.before)=degreeProfile (flipRel Q.before)
  rw [degreeProfile_flip,degreeProfile_flip,h]

private def reads (r s : Fin 3 → Fin 3 → Prop) [DecidableRel r] [DecidableRel s] : Bool :=
  decide (∃ e : Equiv.Perm (Fin 3),∀ i j,s (e i) (e j) ↔ r i j)

private theorem read_iso {r s : Fin 3 → Fin 3 → Prop} [DecidableRel r] [DecidableRel s]
    (h : reads r s=true) : Nonempty (r ≃r s) := by
  obtain ⟨g,ok⟩ := of_decide_eq_true h
  exact ⟨⟨g,fun {_ _} => ok _ _⟩⟩

private def lone (r : Fin 3 → Fin 3 → Prop) [DecidableRel r] := decide (∃ x,∀y,¬r x y ∧ ¬r y x)

private def possible (z : ℕ) : Bool :=
  let r := DeckFour.rel 3 (DeckFour.code z)
  lone r || reads (ChainRel 2) r || reads ForkRel r || reads ForkRel (flipRel r)

set_option maxRecDepth 8192 in
private theorem triples : DeckFour.table3.flatten.all possible=true := by decide +kernel

theorem three_shapes {V : Type} [Fintype V] (H : CausalSet V) [DecidableRel H.before] (size : Fintype.card V=3) :
    (∃ x,Isolated H.before x) ∨ Nonempty (ChainRel 2 ≃r H.before) ∨
    Nonempty (ForkRel ≃r H.before) ∨ Nonempty (ForkRel ≃r flipRel H.before) := by
  classical
  obtain ⟨r,hu,ht,⟨e⟩⟩ := exists_upperTriangular_iso size H
  obtain ⟨z,hz,⟨g⟩⟩ := DeckFour.cover3 r hu ht
  let f := e.trans g
  have ok := List.all_eq_true.mp triples z hz
  simp only [possible,Bool.or_eq_true] at ok
  rcases ok with ((h|h)|h)|h
  · obtain ⟨x,hx⟩ := of_decide_eq_true h
    refine .inl ⟨f.symm x,fun y => ?_⟩
    have h1 := hx (f y)
    have fg := f.apply_symm_apply x
    refine ⟨fun v => h1.1 ?_,fun v => h1.2 ?_⟩
    · simpa only [fg] using f.map_rel_iff.mpr v
    · simpa only [fg] using f.map_rel_iff.mpr v
  · exact .inr (.inl ⟨(read_iso h).some.trans f.symm⟩)
  · exact .inr (.inr (.inl ⟨(read_iso h).some.trans f.symm⟩))
  · exact .inr (.inr (.inr ⟨(read_iso h).some.trans (relIsoFlip f.symm)⟩))

theorem connected_no_lone {V : Type} [Fintype V] {r : V → V → Prop} (con : Connected r)
    (non : 1<Fintype.card V) (x : V) : ¬Isolated r x := by
  intro h
  have all (y : V) : y=x := by
    apply (DeckLocal.Components.walk_keeps (fun p : V => p=x) (fun a b ab => ?_) (con.2 x y)).mp rfl
    constructor
    · intro ax
      exact False.elim ((h b).1 (ax ▸ ab))
    · intro bx
      exact False.elim ((h a).2 (bx ▸ ab))
  have small : Fintype.card V≤1 := Fintype.card_le_one_iff_subsingleton.mpr ⟨fun a b => (all a).trans (all b).symm⟩
  omega

#print axioms three_shapes

end DeckLocal.Seventeen
