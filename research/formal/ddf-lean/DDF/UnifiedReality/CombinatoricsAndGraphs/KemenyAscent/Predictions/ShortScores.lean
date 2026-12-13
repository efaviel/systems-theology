import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.FiniteBox

/-!
# Integer certificates for twelve short initial-run parameters

Here Q = R+1 and H = Q+w+1. The first gap has rank q. After h ∈ {0,1}
ones, w further zeros of rank K = q-h precede the chosen one. The symbols
a, p and s denote twice the initial, intermediate and total position sums.
The score clears the positive denominators in twice the paired comparison
multiplied by the chosen position. See Predictions.Direct for the identity.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def up {α : Type} [CommRing α] (s j p k : α) : α :=
  p * (s - 2*j) - (p - (k-1)*k)^2

def down {α : Type} [CommRing α] (s j p k : α) : α :=
  2*j*(s-p+2*k*(k+1)) - p*s + (p-k*(k+1))^2

def clearTerms {α : Type} [CommRing α] (Q H q K c u v y z : α) : α :=
  c * (q*(q-1)*K*(K-1)*(Q-1)*Q*(Q+1)*H) +
  u * (q*K*(K-1)*(Q+1)*H) +
  v * ((q-1)*K*(K-1)*(Q-1)*H) +
  y * (q*(q-1)*K*(Q-1)*(Q+1)) +
  z * (q*(q-1)*(K-1)*(Q-1)*Q)

def score {α : Type} [CommRing α] (R q h w D : α) : α :=
  let Q := R + 1
  let H := Q + w + 1
  let K := q - h
  let j := H - K
  let a := (R-q)*(R-q+1)
  let p := a+2*h*(R-q+2)
  let s := R*(R+1)+2*D
  clearTerms Q H q K (Q-3*j)
    (up s j a q)
    (down s j a q - 2*j*(q*(R+q+2)+D*(R-q+2)))
    ((w+1)*up s j p K) (w*down s j p K)

private def probe (R q h w d : ℕ) : Bool :=
  decide (0 < score (R : ℤ) q h w (max d ((q-h)*(w+1)) : ℕ))

private def checkRow (R q d : ℕ) : Bool :=
  decide (4*d^2 ≤ R^3) &&
    (List.range (2*R)).all fun w => probe R q 0 (w+1) d && probe R q 1 w d

private theorem row12 : checkRow 12 4 20 = true := by decide +kernel
private theorem row13 : checkRow 13 4 23 = true := by decide +kernel
private theorem row15 : checkRow 15 5 29 = true := by decide +kernel
private theorem row18 : checkRow 18 6 38 = true := by decide +kernel
private theorem row21 : checkRow 21 7 48 = true := by decide +kernel
private theorem row22 : checkRow 22 7 51 = true := by decide +kernel
private theorem row24 : checkRow 24 8 58 = true := by decide +kernel
private theorem row25 : checkRow 25 8 62 = true := by decide +kernel
private theorem row26 : checkRow 26 8 66 = true := by decide +kernel
private theorem row27 : checkRow 27 9 70 = true := by decide +kernel
private theorem row28 : checkRow 28 9 74 = true := by decide +kernel
private theorem row29 : checkRow 29 9 78 = true := by decide +kernel

private theorem hasRow {R q : ℕ} (he : Exceptional R q) :
    ∃ d : ℕ, checkRow R q d = true := by
  unfold Exceptional at he
  rcases he with ⟨rfl, rfl | rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
    ⟨rfl, rfl | rfl⟩ | ⟨rfl, hr, hs⟩ | ⟨rfl, hr, hs⟩
  · exact ⟨20, row12⟩
  · exact ⟨23, row13⟩
  · exact ⟨29, row15⟩
  · exact ⟨38, row18⟩
  · exact ⟨48, row21⟩
  · exact ⟨51, row22⟩
  · interval_cases R
    · exact ⟨58, row24⟩
    · exact ⟨62, row25⟩
    · exact ⟨66, row26⟩
  · interval_cases R
    · exact ⟨70, row27⟩
    · exact ⟨74, row28⟩
    · exact ⟨78, row29⟩

theorem short_score {R q h w : ℕ} {D : ℚ} (he : Exceptional R q)
    (hd : (R : ℚ)^3 < 4 * D^2) (hd0 : 0 ≤ D)
    (hc : (h = 0 ∧ 1 ≤ w) ∨ h = 1) (hw : w < 2*R)
    (hk : ((q : ℚ)-h)*(w+1) ≤ D) :
    ∃ d : ℚ, d ≤ D ∧ 0 < score (R : ℚ) q h w d := by
  obtain ⟨d,hr⟩ := hasRow he
  simp only [checkRow, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true,
    List.mem_range] at hr
  have hb : 4 * (d : ℚ)^2 ≤ (R : ℚ)^3 := by exact_mod_cast hr.1
  have hle : (d : ℚ) ≤ D := by nlinarith only [hd0,hd,hb]
  have hp : probe R q h w d = true := by
    rcases hc with ⟨rfl, hw'⟩ | rfl
    · obtain ⟨v,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : w ≠ 0)
      exact (hr.2 v (by omega)).1
    · exact (hr.2 w hw).2
  have hq : h ≤ q := by unfold Exceptional at he; omega
  let m := max d ((q-h)*(w+1))
  refine ⟨(m : ℚ), ?_, ?_⟩
  · dsimp only [m]
    rw [Nat.cast_max, Nat.cast_mul, Nat.cast_sub hq, Nat.cast_add, Nat.cast_one]
    exact max_le hle hk
  · have hi : 0 < score (R : ℤ) q h w m := of_decide_eq_true hp
    have ht : (0 : ℚ) < ((score (R : ℤ) q h w m : ℤ) : ℚ) := by exact_mod_cast hi
    dsimp only [score, clearTerms, up, down] at ht ⊢
    push_cast at ht
    exact ht

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.Predictions
