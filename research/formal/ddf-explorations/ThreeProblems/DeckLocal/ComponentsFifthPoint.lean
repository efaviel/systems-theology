import DeckLocal.ComponentsSmallOrdinal

namespace DeckLocal.Components

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

/-- The position relative to a fixed two-chain records, in order, whether
the new point precedes its bottom and top and follows its bottom and top. -/
def chainPosition (i : Fin 6) : Bool × Bool × Bool × Bool :=
  match i.val with
  | 1 => (true,true,false,false)
  | 2 => (false,true,false,false)
  | 3 => (false,false,true,true)
  | 4 => (false,false,true,false)
  | 5 => (false,true,true,false)
  | _ => (false,false,false,false)

theorem has_chainPosition {A : Type} (P : CausalSet A) [DecidableRel P.before]
    {a b : A} (ab : P.before a b) (x : A) :
    ∃ i : Fin 6, chainPosition i =
      (decide (P.before x a),decide (P.before x b),decide (P.before a x),decide (P.before b x)) := by
  by_cases xa : P.before x a
  · exact ⟨1,by simp [chainPosition,xa,P.trans xa ab,P.asymm xa,P.asymm (P.trans xa ab)]⟩
  by_cases bx : P.before b x
  · exact ⟨3,by simp [chainPosition,xa,bx,P.trans ab bx,P.asymm bx]⟩
  by_cases ax : P.before a x
  · by_cases xb : P.before x b
    · exact ⟨5,by simp [chainPosition,xa,bx,ax,xb]⟩
    · exact ⟨4,by simp [chainPosition,xa,bx,ax,xb]⟩
  · by_cases xb : P.before x b
    · exact ⟨2,by simp [chainPosition,xa,bx,ax,xb]⟩
    · exact ⟨0,by simp [chainPosition,xa,bx,ax,xb]⟩

/-- In a two-plus-two, an attachment with a predecessor in the first
chain has no successor in the second chain. -/
theorem no_cross_attachment {A : Type} (P : CausalSet A) {a b c d x : A}
    (ab : P.before a b) (cd : P.before c d) (ad : ¬ P.before a d)
    (pre : P.before a x ∨ P.before b x) : ¬ (P.before x c ∨ P.before x d) := by
  have ax : P.before a x := pre.elim id (fun bx => P.trans ab bx)
  intro suc
  exact ad (P.trans ax (suc.elim (fun xc => P.trans xc cd) id))

#print axioms has_chainPosition
#print axioms no_cross_attachment

end DeckLocal.Components
