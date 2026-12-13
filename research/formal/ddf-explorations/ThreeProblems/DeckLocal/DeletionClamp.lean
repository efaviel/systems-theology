import DeckLocal.DeletionBounds
import DeckLocal.DeletionHomogeneous

/-! A bounded extension of an arbitrary strict finite order and its two singleton factors. -/

namespace DeckLocal.Deletion

open Finset
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {m : ℕ}

abbrev highPoint (m : ℕ) : Fin (m+2) := Fin.last (m+1)

theorem before_positive {r : Fin m → Fin m → Prop} {a b : Fin (m+2)} (h : addBoundsRel r a b) :
    0 < b.val := by
  rcases h with ⟨_,h⟩|⟨_,h⟩|⟨_,h,_⟩ <;> omega

theorem before_below {r : Fin m → Fin m → Prop} {a b : Fin (m+2)} (h : addBoundsRel r a b) :
    a.val < m+1 := by
  rcases h with ⟨h,_⟩|⟨h,_⟩|⟨h,_,_⟩ <;> omega

theorem middle_cases (x : Fin (m+2)) :
    x=0 ∨ x=highPoint m ∨ ∃ i : Fin m, x=middle m i := by
  by_cases lo : x.val=0
  · exact Or.inl (Fin.ext lo)
  by_cases hi : x.val=m+1
  · exact Or.inr (.inl (Fin.ext hi))
  exact Or.inr (.inr ⟨⟨x.val-1,by omega⟩,Fin.ext (by change x.val=x.val-1+1; omega)⟩)

def capped (P : CausalSet (Fin m)) : BoundedCausalSet (Fin (m+2)) where
  before := addBoundsRel P.before
  irrefl x := by
    rintro (⟨a,b⟩|⟨a,b⟩|⟨_,_,h⟩)
    · omega
    · omega
    · exact P.irrefl _ h
  trans := by
    intro x y z xy yz
    rcases xy with ⟨hx,_⟩|⟨_,hy⟩|⟨hx,hy,e⟩
    · exact Or.inl ⟨hx,before_positive yz⟩
    · have := before_below yz
      omega
    · rcases yz with ⟨lo,_⟩|⟨_,top⟩|⟨_,hz,f⟩
      · omega
      · exact Or.inr (.inl ⟨by omega,top⟩)
      · exact Or.inr (.inr ⟨hx,hz,P.trans e f⟩)
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := highPoint m
  bot_before x ne := Or.inl ⟨rfl,Nat.pos_of_ne_zero (fun e => ne (Fin.ext e))⟩
  before_top x ne := Or.inr (.inl ⟨by
    have h : x.val≠m+1 := fun e => ne (Fin.ext e)
    omega,rfl⟩)

instance (P : CausalSet (Fin m)) [DecidableRel P.before] : DecidableRel (capped P).before :=
  addBoundsRel_decidable P.before

private abbrev tip : Unit → Unit → Prop := fun _ _ => False

abbrev orderedTips (r : Fin m → Fin m → Prop) :=
  Components.join True False tip (Components.join False True tip r)

private def number : Unit ⊕ (Unit ⊕ Fin m) → Fin (m+2)
  | .inl _ => 0
  | .inr (.inl _) => highPoint m
  | .inr (.inr i) => middle m i

private theorem number_bijective (m : ℕ) : Function.Bijective (@number m) := by
  constructor
  · rintro (a|b|i) (c|d|j) eq
    · rfl
    · have h : 0=m+1 := congrArg Fin.val eq
      omega
    · have h : 0=j.val+1 := congrArg Fin.val eq
      omega
    · have h : m+1=0 := congrArg Fin.val eq
      omega
    · rfl
    · have h : m+1=j.val+1 := congrArg Fin.val eq
      omega
    · have h : i.val+1=0 := congrArg Fin.val eq
      omega
    · have h : i.val+1=m+1 := congrArg Fin.val eq
      omega
    · exact congrArg (fun x : Fin m => Sum.inr (Sum.inr x)) ((middle m).injective eq)
  · intro y
    rcases middle_cases y with rfl|rfl|⟨i,rfl⟩
    · exact ⟨.inl (),rfl⟩
    · exact ⟨.inr (.inl ()),rfl⟩
    · exact ⟨.inr (.inr i),rfl⟩

noncomputable def tipsIso (r : Fin m → Fin m → Prop) : orderedTips r ≃r addBoundsRel r where
  toEquiv := Equiv.ofBijective number (number_bijective m)
  map_rel_iff' := by
    rintro (a|b|i) (c|d|j)
    · exact iff_false_intro fun h => (Nat.lt_irrefl 0) (before_positive h)
    · exact iff_true_intro (Or.inl ⟨rfl,Nat.zero_lt_succ m⟩)
    · exact iff_true_intro (Or.inl ⟨rfl,Nat.zero_lt_succ j.val⟩)
    · exact iff_false_intro fun h => (Nat.lt_irrefl 0) (before_positive h)
    · exact iff_false_intro fun h => (Nat.lt_irrefl (m+1)) (before_below h)
    · exact iff_false_intro fun h => (Nat.lt_irrefl (m+1)) (before_below h)
    · exact iff_false_intro fun h => (Nat.lt_irrefl 0) (before_positive h)
    · exact iff_true_intro (Or.inr (.inl ⟨Nat.succ_lt_succ i.isLt,rfl⟩))
    · exact (middleIso r).map_rel_iff

theorem homogeneous_capped {r s : Fin m → Fin m → Prop} (h : HomogeneousCounts r s) :
    HomogeneousCounts (addBoundsRel r) (addBoundsRel s) := by
  have twice := homogeneous_join (homogeneous_join h tip False True) tip True False
  intro I _ p hp
  exact (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr (tipsIso r))).symm.trans
    ((twice I p hp).trans (Nat.card_congr ((RelIso.refl p).relEmbeddingCongr (tipsIso s))))

#print axioms homogeneous_capped

end DeckLocal.Deletion
