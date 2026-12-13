import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.GapDefinitions

/-!
# Scalar tests for the finite median range

R counts all ones and q counts ones after the first gap. At the chosen
one K ones remain. G zeros precede it, and j = R + 1 + G - K is its
position. The first two corrections keep their individual gains.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum

def medFirst (R q : ℚ) : Gap := ⟨tri (R-q), q, R+1⟩

def medNext (R q r : ℚ) : Gap := ⟨tri (R-r)+q-r, r, R+1+1⟩

def medMin (q K G : ℚ) : ℚ := q + K*(G-1)

def medCredit (R q K G : ℚ) : ℚ :=
  let j := R+1+G-K
  j*(5*q-R-2)/(5*q*(R+1)*(R+2))

def medMain (R q K G U : ℚ) : ℚ :=
  let Q := R+1
  let H := Q+G
  let j := H-K
  (-j)*K/(H*(H-1)) - j*(R+q+2)/(Q*(R+2)) + medCredit R q K G * U +
    gapCorrection (tri R+U) j (medFirst R q) -
    charge Q H K (strongRate R q j) (medFirst R q)

def medFront (R q K G : ℚ) : ℚ :=
  medCredit R q K G + correctionSlope (R+1+G-K) (medFirst R q)

def medBack (R q K G : ℚ) : ℚ :=
  let Q := R+1
  let H := Q+G
  let j := H-K
  (R-K)*(R-K+1)/((K-1)*(H-1)*H) + 2*j*G/(q*Q*H) -
    j*(R-q+2)/(q*Q*(R+2))

def medSecond (R q K G r : ℚ) : ℚ :=
  let Q := R+1
  let H := Q+G
  let j := H-K
  gapCorrection (tri R+q+r+K*(G-2)) j (medNext R q r) -
    charge Q H K (strongRate R q j) (medNext R q r)

def medBound (R q K G d : ℚ) : ℚ :=
  let L := medMin q K G
  medMain R q K G L + min (medFront R q K G) (medBack R q K G) * max (d-L) 0

def medSingle (R q K d : ℚ) : ℚ :=
  let j := R+1+1-K
  pairTest R q K j (tri (R-K)+q-K) (tri R+d) [medFirst R q]

def medCut (R : ℕ) : ℕ := Nat.sqrt (R^3/4)+1

def medRank (q : ℕ) : ℕ := q-(q-1)/2

def SingleChecks : Prop :=
  ∀ R q : ℕ, 10 ≤ R → R ≤ 65 → R ≤ 3*q → q < R →
    0 < medSingle R q (medRank q) (medCut R)

def SeveralChecks : Prop :=
  ∀ R q G r : ℕ, 10 ≤ R → R ≤ 65 → R ≤ 3*q → q < R →
    2 ≤ G → G ≤ 3*(R+1) → medRank q ≤ r → r ≤ q →
    0 < medBound R q (medRank q) G (medCut R) +
      max (medSecond R q (medRank q) G r) 0

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
