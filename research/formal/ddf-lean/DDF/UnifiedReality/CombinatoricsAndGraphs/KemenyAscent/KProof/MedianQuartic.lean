import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Quartic
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.MedianScalar

/-!
# Coefficients for a finite median comparison

The two flags z and w select the front slope, the back slope, or neither.
A common positive denominator eliminates division. The quartic is the sum
of a quadratic times H(H-1), a linear term, and a multiple of jG(H-1).
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

def coeff {α : Type} [CommRing α] (R q K d z w : α) : Row α :=
  let Q := R+1
  let X := R+2
  let J := Q-K
  let T := R*Q
  let P := (R-q)*(Q-q)
  let Z := 10*q*(q-1)*R*Q*X
  let A₀ := 5*q*X*(P*T-(P-q*(q-1))^2) + 5*(q-1)*R*(-P*T+(P-q*(q+1))^2) -
    10*q*(q-1)*R*(2*Q+2+K)*(Q-q)
  let Aⱼ := -10*q*X*P+10*q*(q-1)*R*Q
  let Aₕ := -5*q*(q-1)*R*Q
  let Aⱼₕ := -8*q*(q-1)*R
  let F₁ := 2*(q-1)*R*(5*q-R+8)
  let F₀ := 10*P*(R+2*q)+F₁*J
  let X₀ := q-K+z*(d-(q-K))
  let X₁ := (1-z)*K
  let U₀ := w*(d-(q-K))
  let U₁ := -w*K
  let B₀ := 10*(q-1)*R*(R-q+2)
  let B₂ := 20*(q-1)*R*X*(K-1)
  let a₀ := (K-1)*(A₀+Aⱼ*J+Aₕ*Q+Aⱼₕ*J*Q+F₀*X₀-B₀*J*U₀)
  let a₁ := (K-1)*(Aⱼ+Aₕ+Aⱼₕ*(J+Q)+F₀*X₁+F₁*X₀-B₀*(J*U₁+U₀))
  let a₂ := (K-1)*(Aⱼₕ+F₁*X₁-B₀*U₁)
  let b₀ := Z*((R-K)*(R-K+1)*U₀-(K-1)*K*J)
  let b₁ := Z*((R-K)*(R-K+1)*U₁-(K-1)*K)
  let c₀ := B₂*U₀
  let c₁ := B₂*U₁
  ⟨a₂+c₁, a₁+a₂*(Q+R)+c₀+c₁*(J+R),
    a₀+a₁*(Q+R)+a₂*Q*R+c₀*(J+R)+c₁*J*R,
    a₀*(Q+R)+a₁*Q*R+c₀*J*R+b₁, a₀*Q*R+b₀⟩

def cut (q K d : ℕ) : ℕ := (d-q)/K+1

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median
