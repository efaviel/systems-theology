import FCBulk.ConeAll
import FCBulk.ConeIndex

namespace ThreeProblems.FCBulk
open ThreeProblems.FCDual
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

theorem seven_catalogue_checked (A : List Nat) (hm : A ∈ FCExact.Seven.positive) :
    ¬HasDeficientExtension (maskFamily 7 A) :=
  foundation_seven_of_checked ConeAll.checked A hm

theorem eight_catalogue_checked (A : List Nat) (hm : A ∈ FCExact.Eight.positive) :
    ¬HasDeficientExtension (maskFamily 8 A) :=
  foundation_eight_of_checked ConeAll.checked A hm

theorem supplement_catalogue_checked (A : List Nat) (hm : A ∈ supplement) :
    ¬HasDeficientExtension (maskFamily 8 A) :=
  supplement_of_checked ConeAll.checked A hm

#print axioms seven_catalogue_checked
#print axioms eight_catalogue_checked
#print axioms supplement_catalogue_checked
end ThreeProblems.FCBulk
