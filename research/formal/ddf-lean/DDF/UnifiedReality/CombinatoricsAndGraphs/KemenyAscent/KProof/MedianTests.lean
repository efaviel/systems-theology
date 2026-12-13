import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.MedianQuartic
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum.MedianExceptions
import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal.Bernstein

/-!
# Interval tests for the finite median quartics

A successful Bernstein test handles a whole interval. The fallback checks
each integer in that interval against the polynomial or the exceptional
list. The exceptions are settled using the second gap.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median

open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KLocal
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

set_option maxHeartbeats 4000000
set_option maxRecDepth 16384

def points (R q : ℕ) (p : Row ℤ) (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => points R q p lo n && (decide (0 < eval p (lo+n : ℕ)) ||
    decide ((R,q,lo+n) ∈ medianExceptions))

def interval (R q : ℕ) (p : Row ℤ) (lo hi : ℕ) : Bool :=
  passes p lo hi || points R q p lo (hi+1-lo)

def tests (R q : ℕ) : Bool :=
  let K := medRank q
  let d := medCut R
  let m := cut q K d
  interval R q (coeff R q K d 1 0) 2 m &&
  interval R q (coeff R q K d 0 1) 2 m &&
  interval R q (coeff R q K d 0 0) (m+1) (3*(R+1))

def up (R : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => up R n && (decide (3*n < R) || tests R n)

def block (lo : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => block lo n && up (lo+n) (lo+n)

def Covered (lo hi : ℕ) : Prop :=
  ∀ R q : ℕ, lo ≤ R → R < hi → R ≤ 3*q → q < R → tests R q = true

theorem Covered.join {a b c : ℕ} (hab : Covered a b) (hbc : Covered b c) :
    Covered a c := by
  intro R q hl hu hq hqr
  rcases lt_or_ge R b with h | h
  · exact hab R q hl h hq hqr
  · exact hbc R q h hu hq hqr

private theorem up_ok (R n q : ℕ) (h : up R n = true) (hq : R ≤ 3*q) (hqr : q < n) :
    tests R q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [up, Bool.and_eq_true] at h
    by_cases he : q = n
    · subst q
      simpa only [decide_eq_false (not_lt.mpr hq), Bool.false_or] using h.2
    · exact ih h.1 (by omega)

theorem of_block (lo n : ℕ) (h : block lo n = true) : Covered lo (lo+n) := by
  induction n with
  | zero => intro R q hl hu; omega
  | succ n ih =>
    rw [block, Bool.and_eq_true] at h
    intro R q hl hu hq hqr
    by_cases he : R = lo+n
    · subst R
      exact up_ok _ _ _ h.2 hq hqr
    · exact ih h.1 R q hl (by omega) hq hqr

private theorem points_ok (R q : ℕ) (p : Row ℤ) (lo n G : ℕ)
    (h : points R q p lo n = true) (hl : lo ≤ G) (hu : G < lo+n)
    (hne : (R,q,G) ∉ medianExceptions) :
    0 < eval p G := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [points, Bool.and_eq_true] at h
    by_cases he : G = lo+n
    · subst G
      simpa only [decide_eq_false hne, Bool.or_false, decide_eq_true_eq] using h.2
    · exact ih h.1 (by omega)

private def liftRow (p : Row ℤ) : Row ℚ := ⟨p.a, p.b, p.c, p.d, p.e⟩

private theorem lift_coeff (R q K d z w : ℤ) :
    liftRow (coeff R q K d z w) = coeff (R : ℚ) q K d z w := by
  simp [liftRow, coeff]

private theorem interval_ok (R q G lo hi : ℕ) (p : Row ℤ)
    (h : interval R q p lo hi = true) (hl : lo ≤ G) (hu : G ≤ hi)
    (hne : (R,q,G) ∉ medianExceptions) : 0 < eval (liftRow p) G := by
  rw [interval, Bool.or_eq_true] at h
  rcases h with h | h
  · exact passes_row_pos p lo hi G h (by exact_mod_cast hl) (by exact_mod_cast hu)
  · have hp := points_ok R q p lo (hi+1-lo) G h hl (by omega) hne
    unfold eval at hp ⊢
    dsimp only [liftRow]
    exact_mod_cast hp

theorem interval_coeff (R q K d G lo hi : ℕ) (z w : ℤ)
    (h : interval R q (coeff R q K d z w) lo hi = true) (hl : lo ≤ G) (hu : G ≤ hi)
    (hne : (R,q,G) ∉ medianExceptions) :
    0 < eval (coeff (R : ℚ) q K d z w) G := by
  have he := interval_ok R q G lo hi _ h hl hu hne
  rw [lift_coeff] at he
  simpa only [Int.cast_natCast] using he

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KProof.Median
