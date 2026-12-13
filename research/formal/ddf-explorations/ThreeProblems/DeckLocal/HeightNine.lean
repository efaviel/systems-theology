import DeckLocal.HeightBudget
import DeckLocal.CardCount

/-! One ordinary directed k-deck suffices for the marked endpoint moments. -/

namespace DeckLocal.Height

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

variable {n k d : ℕ}

theorem momentData_of_sameDeck {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (deck : SameDeck r s k) (hkn : k≤n) (hn : 0<n) : MomentData r s k := by
  intro d hd cuts
  apply affine_of_tuple hn _ cuts
  intro W
  convert! DeckLocal.allMapWeight_eq deck hkn (fun _ A => W A) (by simpa using hd) using 2 <;>
    exact congrArg (@Fintype.elems (Fin (d+2) → Fin n)) (Subsingleton.elim _ _)

theorem iso_of_nine_and_cuts (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (separates : ∀ x y,Ambiguous A.before x y →
      ∃ d,d≤7 ∧ ∃ cuts : Fin d → Cut,
        weight cuts (label A.before x) (label A.before y) ≠ 0 ∧
        ∀ i j,Ambiguous A.before i j → (i,j) ≠ (x,y) →
          weight cuts (label A.before i) (label A.before j)=0) :
    Nonempty (A.before ≃r B.before) := by
  apply reconstruct_by_cuts A B five.2.2.2.1 (momentData_of_sameDeck deck hn (by omega))
  intro x y h
  obtain ⟨d,hd,e⟩ := separates x y h
  exact ⟨d,by omega,e⟩

/-- Eight unresolved comparisons with distinct ordered degree labels fit in the 9-deck. -/
theorem iso_of_nine_and_few_pairs (A B : BoundedCausalSet (Fin n))
    [DecidableRel A.before] [DecidableRel B.before] (hn : 9≤n)
    (five : SameFiveInvariants A B) (deck : SameDeck A.before B.before 9)
    (count : (unresolved A.before).card≤8)
    (different : Set.InjOn (key A.before) ↑(unresolved A.before)) :
    Nonempty (A.before ≃r B.before) :=
  reconstruct_few_pairs A B five.2.2.2.1 (momentData_of_sameDeck deck hn (by omega))
    (by omega) different

#print axioms momentData_of_sameDeck
#print axioms iso_of_nine_and_cuts
#print axioms iso_of_nine_and_few_pairs

end DeckLocal.Height
