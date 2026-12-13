import DeckLocal.DeletionMargins

/-! A single new least point preserves the scalar invariants and all equal proper decks. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical

variable {m : ℕ}

abbrev lowerRaw {A : Type} (r : A → A → Prop) := Components.join True False (fun _ _ : Unit => False) r

def lowerIndex (m : ℕ) : Unit ⊕ Fin m ≃ Fin (m+1) where
  toFun := Sum.elim (fun _ => 0) Fin.succ
  invFun := Fin.cases (.inl ()) (fun i => .inr i)
  left_inv := by rintro (u|i) <;> rfl
  right_inv := by intro i; cases i using Fin.cases <;> rfl

def lower (P : CausalSet (Fin m)) : CausalSet (Fin (m+1)) where
  before x y := lowerRaw P.before ((lowerIndex m).symm x) ((lowerIndex m).symm y)
  irrefl x := by
    cases (lowerIndex m).symm x with
    | inl _ => exact id
    | inr i => exact P.irrefl i
  trans {x y z} := by
    rcases (lowerIndex m).symm x with u|i <;> rcases (lowerIndex m).symm y with v|j <;>
      rcases (lowerIndex m).symm z with w|l <;> simp only [lowerRaw,Components.join,false_implies,
        implies_true,true_implies]
    exact P.trans
  finiteDiamond _ _ := Set.toFinite _

noncomputable instance (P : CausalSet (Fin m)) : DecidableRel (lower P).before := Classical.decRel _

def lowerIso (P : CausalSet (Fin m)) : (lower P).before ≃r lowerRaw P.before :=
  ⟨(lowerIndex m).symm,Iff.rfl⟩

theorem lower_homogeneous {P Q : CausalSet (Fin m)} (h : HomogeneousCounts P.before Q.before) :
    HomogeneousCounts (lower P).before (lower Q).before := by
  intro I _ p hp
  exact (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr (lowerIso P))).trans
    (((homogeneous_join h (fun _ _ : Unit => False) True False) I p hp).trans
    (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr (lowerIso Q))).symm)

theorem lower_degree {P Q : CausalSet (Fin m)} [DecidableRel P.before] [DecidableRel Q.before]
    (h : degreeProfile P.before=degreeProfile Q.before) :
    degreeProfile (lower P).before=degreeProfile (lower Q).before :=
  (degreeProfile_congr (lowerIso P)).trans ((degree_join h (fun _ _ : Unit => False) True False).trans
    (degreeProfile_congr (lowerIso Q)).symm)

private theorem points_first {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop)
    [DecidableRel r] (x : A) (u : Unit) :
    (intervalPoints (lowerRaw r) (.inl u) (.inr x)).card=inDeg r x := by
  classical
  unfold intervalPoints inDeg
  rw [Components.filter_sum_card]
  simp [lowerRaw,Components.join]

private theorem points_old {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop)
    [DecidableRel r] (x y : A) :
    (intervalPoints (lowerRaw r) (.inr x) (.inr y)).card=(intervalPoints r x y).card := by
  classical
  unfold intervalPoints
  rw [Components.filter_sum_card]
  simp [lowerRaw,Components.join]
  exact Components.filter_card_irrel _ _ _ _

private theorem lower_bins {A : Type} [Fintype A] [DecidableEq A] (r : A → A → Prop)
    [DecidableRel r] (t : ℕ) :
    intervalAbundance (lowerRaw r) t=(univ.filter fun x => inDeg r x=t).card+intervalAbundance r t := by
  classical
  let first : A ↪ (Unit ⊕ A) × (Unit ⊕ A) :=
    ⟨fun x => (.inl (),.inr x),fun _ _ eq => Sum.inr.inj (congrArg Prod.snd eq)⟩
  let old : A × A ↪ (Unit ⊕ A) × (Unit ⊕ A) :=
    ⟨fun z => (.inr z.1,.inr z.2),fun _ _ eq => Prod.ext
      (Sum.inr.inj (congrArg Prod.fst eq)) (Sum.inr.inj (congrArg Prod.snd eq))⟩
  let F := univ.filter fun x => inDeg r x=t
  let E := univ.filter fun z : A×A => r z.1 z.2 ∧ (intervalPoints r z.1 z.2).card=t
  let U := univ.filter fun z : (Unit ⊕ A) × (Unit ⊕ A) =>
    lowerRaw r z.1 z.2 ∧ (intervalPoints (lowerRaw r) z.1 z.2).card=t
  have fa (i : A) : first i=(.inl (),.inr i) := rfl
  have oa (z : A×A) : old z=(.inr z.1,.inr z.2) := rfl
  have partition : U=F.map first ∪ E.map old := by
    ext z
    rcases z with ⟨⟨⟩|i,⟨⟩|j⟩ <;>
      simp only [U,F,E,mem_union,mem_map,mem_filter,mem_univ,true_and,fa,oa,points_old] <;>
      simp [lowerRaw,Components.join,Prod.exists]
    rw [points_first]
  have dis : Disjoint (F.map first) (E.map old) := by
    apply disjoint_left.mpr
    intro z ha hb
    obtain ⟨i,_,rfl⟩ := mem_map.mp ha
    obtain ⟨w,_,hw⟩ := mem_map.mp hb
    rw [oa,fa] at hw
    exact Sum.inr_ne_inl (Prod.mk.inj hw).1
  change U.card=F.card+E.card
  rw [partition,card_union_of_disjoint dis,card_map,card_map]

theorem lower_intervals {P Q : CausalSet (Fin m)} [DecidableRel P.before] [DecidableRel Q.before]
    (prof : degreeProfile P.before=degreeProfile Q.before)
    (bins : ∀ t, intervalAbundance P.before t=intervalAbundance Q.before t) (t : ℕ) :
    intervalAbundance (lower P).before t=intervalAbundance (lower Q).before t := by
  classical
  rw [intervalAbundance_congr (lowerIso P),intervalAbundance_congr (lowerIso Q),lower_bins,lower_bins,bins]
  have ins := congrArg (Multiset.countP (fun d : ℕ × ℕ => d.2=t)) prof
  simpa only [degreeProfile,Multiset.countP_map,← Finset.filter_val,Finset.card_val] using
    congrArg (· + intervalAbundance Q.before t) ins

theorem lower_decks {P Q : CausalSet (Fin m)} [DecidableRel P.before] [DecidableRel Q.before]
    {k : ℕ} (d : SameDeck P.before Q.before k) (hk : k ≤ m) :
    ∀ j ≤ k, SameDeck (lower P).before (lower Q).before j := by
  classical
  have ch := Components.counts_of_raw_deck d hk
  have lifted : Components.CountsThrough k (lowerRaw P.before) (lowerRaw Q.before) := by
    intro I inst p hi
    rw [Components.card_join,Components.card_join]
    apply Finset.sum_congr rfl
    intro U _
    have le := Fintype.card_le_of_injective (fun u : ↥(Uᶜ : Set I) => u.val) Subtype.val_injective
    exact congrArg (Components.coefficient True False p (fun _ _ : Unit => False) U * ·)
      (ch _ _ (le.trans hi))
  exact fun _ hj => Components.raw_deck_of_counts
    (Components.counts_congr (lowerIso P).symm (lowerIso Q).symm lifted) hj

#print axioms lower_decks
#print axioms lower_intervals

end DeckLocal.Deletion
