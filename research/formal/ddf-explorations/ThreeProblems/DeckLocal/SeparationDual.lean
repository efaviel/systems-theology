import DeckLocal.CardCount

/-! Reversing every arrow commutes with the ordinary directed deck. -/

namespace DeckLocal.Separation

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

private def transposeCard (M : List (List Bool)) : List (List Bool) :=
  List.ofFn fun i : Fin M.length => M.map fun row => row.getD i.val false

private theorem transpose_matrix {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r] (l : List (Fin n)) :
    transposeCard (cardMatrix r l) = cardMatrix (flipRel r) l := by
  apply List.ext_getElem
  · simp [transposeCard,cardMatrix]
  · intro i hi _
    have small : i<l.length := by simpa [transposeCard,cardMatrix] using hi
    simp only [transposeCard,List.getElem_ofFn,cardMatrix,List.getElem_map,List.map_map]
    apply List.map_congr_left
    intro j _
    have z : l[i]? = some l[i] := List.getElem?_eq_getElem small
    simp [Function.comp_apply,flipRel,z]
    exact decide_eq_decide.mpr Iff.rfl

theorem sameDeck_flip {n k : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) : SameDeck (flipRel r) (flipRel s) k := by
  obtain ⟨f,g,hf,hg,eq⟩ := deck
  refine ⟨f,g,hf,hg,?_⟩
  simpa only [List.map_map,Function.comp_def,transpose_matrix] using eq.map transposeCard

def reverseOrder {α : Type*} [Fintype α] (P : BoundedCausalSet α) : BoundedCausalSet α where
  before := flipRel P.before
  irrefl := P.irrefl
  trans := fun h g => P.trans g h
  finiteDiamond := fun _ _ => Set.toFinite _
  bot := P.top
  top := P.bot
  bot_before := P.before_top
  before_top := P.bot_before

instance {α : Type*} [Fintype α] (P : BoundedCausalSet α) [DecidableRel P.before] :
    DecidableRel (reverseOrder P).before := fun x y => inferInstanceAs (Decidable (P.before y x))

#print axioms sameDeck_flip

end DeckLocal.Separation

