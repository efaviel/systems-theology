import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianFactors

/-! # The three quartics have the signs of the corresponding rational tests -/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal

set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

private theorem expand_quartic (R Q J K q d z w G Z A Aj AH AjH F₀ F₁ B₀ B₂ T : ℚ) :
    let X₀ := q-K+z*(d-(q-K))
    let X₁ := (1-z)*K
    let U₀ := w*(d-(q-K))
    let U₁ := -w*K
    let a₀ := (K-1)*(A+Aj*J+AH*Q+AjH*J*Q+F₀*X₀-B₀*J*U₀)
    let a₁ := (K-1)*(Aj+AH+AjH*(J+Q)+F₀*X₁+F₁*X₀-B₀*(J*U₁+U₀))
    let a₂ := (K-1)*(AjH+F₁*X₁-B₀*U₁)
    let b₀ := Z*(T*U₀-(K-1)*K*J)
    let b₁ := Z*(T*U₁-(K-1)*K)
    let c₀ := B₂*U₀
    let c₁ := B₂*U₁
    let p : Row ℚ := ⟨a₂+c₁, a₁+a₂*(Q+R)+c₀+c₁*(J+R),
      a₀+a₁*(Q+R)+a₂*Q*R+c₀*(J+R)+c₁*J*R,
      a₀*(Q+R)+a₁*Q*R+c₀*J*R+b₁, a₀*Q*R+b₀⟩
    let L := q+K*(G-1)
    let V := w*(d-L)
    let j := J+G
    let H := Q+G
    eval p G =
      (K-1)*H*(R+G)*(A+Aj*j+AH*H+AjH*j*H+(F₀+F₁*G)*(L+z*(d-L))-B₀*j*V) +
      Z*(T*V-(K-1)*K*j) + B₂*V*j*G*(R+G) := by
  dsimp only [eval]
  ring

private theorem row_expand (R q K d z w G : ℚ) :
    let H := R+1+G
    let j := H-K
    let L := medMin q K G
    let V := w*(d-L)
    eval (coeff R q K d z w) G =
      (K-1)*H*(R+G)*(mainNum R q K H j + frontNum R q j*(L+z*(d-L)) -
        10*(q-1)*R*(R-q+2)*j*V) +
      scale R q*((R-K)*(R-K+1)*V-(K-1)*K*j) +
      20*(q-1)*R*(R+2)*(K-1)*V*j*G*(R+G) := by
  dsimp only [coeff]
  rw [expand_quartic]
  dsimp only [medMin, mainNum, frontNum, scale]
  rw [show R+1-K+G=R+1+G-K by ring,
    show 10*((R-q)*(R+1-q))*(R+2*q)+2*(q-1)*R*(5*q-R+8)*(R+1-K) +
      2*(q-1)*R*(5*q-R+8)*G =
      10*((R-q)*(R+1-q))*(R+2*q)+2*(q-1)*R*(5*q-R+8)*(R+1+G-K) by ring]
  ring

theorem coeff_sign (R q K d z w G : ℚ) (hR : 0 < R) (hq : 1 < q)
    (hK : 1 < K) (hG : 1 ≤ G)
    (hp : 0 < eval (coeff R q K d z w) G) :
    0 < medMain R q K G (medMin q K G) +
      (z*medFront R q K G + w*medBack R q K G)*(d-medMin q K G) := by
  let H := R+1+G
  let j := H-K
  let L := medMin q K G
  let Z := scale R q
  let Y := R+G
  have hH : 0 < H := by dsimp only [H]; linarith
  have hY : 0 < Y := by dsimp only [Y]; linarith
  have hq0 : 0 < q := by linarith
  have hq1 : 0 < q-1 := by linarith
  have hZ : 0 < Z := by dsimp only [Z,scale]; positivity
  have hK' : 0 < K-1 := by linarith
  have hc : H-1=Y := by dsimp only [H,Y]; ring
  have hdiv : H*Y*((-j)*K/(H*Y)) = (-j)*K := by field_simp
  have hm := main_num R q K G L hR hq
  change Z * medMain R q K G L = Z * ((-j)*K/(H*(H-1))) +
    mainNum R q K H j + frontNum R q j * L at hm
  rw [hc] at hm
  have hf : Z * medFront R q K G = frontNum R q j := front_num R q K G hR hq
  have hb := back_num R q K G hR hq hK hG
  change Z*(K-1)*H*Y*medBack R q K G =
    Z*((R-K)*(R-K+1)) + 20*(q-1)*R*(R+2)*(K-1)*j*G*Y -
      10*(q-1)*R*(R-q+2)*(K-1)*j*H*Y at hb
  have hv : eval (coeff R q K d z w) G =
      Z*(K-1)*H*Y*(medMain R q K G L +
        (z*medFront R q K G+w*medBack R q K G)*(d-L)) := by
    rw [row_expand]
    change (K-1)*H*Y*(mainNum R q K H j + frontNum R q j*(L+z*(d-L)) -
        10*(q-1)*R*(R-q+2)*j*(w*(d-L))) +
      Z*((R-K)*(R-K+1)*(w*(d-L))-(K-1)*K*j) +
      20*(q-1)*R*(R+2)*(K-1)*(w*(d-L))*j*G*Y = _
    linear_combination -(K-1)*H*Y*hm - z*(d-L)*(K-1)*H*Y*hf - w*(d-L)*hb -
      Z*(K-1)*hdiv
  rw [hv] at hp
  exact pos_of_mul_pos_right hp (by positivity)

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median
