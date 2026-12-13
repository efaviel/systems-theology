import FCExact.CapLocal
import FCPositive.Subjects

/-! Two nine-point positive rows in the eight-point-only cap-four construction. -/

namespace ThreeProblems.FCRegular.Extra

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open ThreeProblems.FCExact.Catalogue ThreeProblems.FCExact.CapThree ThreeProblems.FCDual

set_option maxHeartbeats 2600000
set_option maxRecDepth 131072

def first : List ℕ := [60,85,106,149,170,209,226,240,281,294,308,312]
def second : List ℕ := [83,108,147,172,209,210,228,232,284,291,325,330]

def six : List ℕ := [166,177,184,202,204,209]
def five : List ℕ := [120,142,180,210,225]

private def injectSix : Fin 8 ↪ Fin 9 :=
  ⟨![8,6,7,3,2,4,1,5],by decide +kernel⟩

private def injectFive : Fin 8 ↪ Fin 9 :=
  ⟨![5,0,1,4,8,3,2,6],by decide +kernel⟩

theorem first_positive (h : ¬ HasDeficientExtension (unpack 8 six)) :
    ¬ HasDeficientExtension (unpack 9 first) :=
  fun bad => h (pullback_deficient injectSix (by decide +kernel) bad)

theorem second_positive (h : ¬ HasDeficientExtension (unpack 8 five)) :
    ¬ HasDeficientExtension (unpack 9 second) :=
  fun bad => h (pullback_deficient injectFive (by decide +kernel) bad)

theorem positives (good : EightPositive) :
    (¬ HasDeficientExtension (unpack 9 first)) ∧ (¬ HasDeficientExtension (unpack 9 second)) :=
  ⟨first_positive (good 894 (by decide +kernel) six (by decide +kernel)),
   second_positive (good 820 (by decide +kernel) five (by decide +kernel))⟩

#print axioms first_positive
#print axioms second_positive
#print axioms positives

end ThreeProblems.FCRegular.Extra
