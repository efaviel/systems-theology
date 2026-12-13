import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Quartic

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite

def entry (R d packed q : ℕ) : Bool :=
  decide (q < 2) || decide (4 * (q * R - 1)^2 ≤ R^3) ||
    decide (Exceptional R q) || check R q d (packed / 8^q % 8)

def upto (R d packed : ℕ) : ℕ → Bool
  | 0 => true
  | n + 1 => upto R d packed n && entry R d packed (n + 1)

def block : ℕ → List (ℕ × ℕ) → Bool
  | _, [] => true
  | R, (d, packed) :: rest => upto R d packed (R / 3) && block (R + 1) rest

/-- Each row carries a lower bound d for the excess and base-eight digits
giving a suitable rank offset for each possible suffix count. -/
def Covers (lo hi : ℕ) : Prop :=
  ∀ R : ℕ, lo ≤ R → R < hi → ∃ d packed : ℕ, upto R d packed (R / 3) = true

theorem Covers.join {a b c : ℕ} (hab : Covers a b) (hbc : Covers b c) : Covers a c := by
  intro R hl hu
  rcases lt_or_ge R b with h | h
  · exact hab R hl h
  · exact hbc R h hu

theorem covers_of_block (lo : ℕ) (data : List (ℕ × ℕ)) (hb : block lo data = true) :
    Covers lo (lo + data.length) := by
  induction data generalizing lo with
  | nil =>
    intro R hl hu
    simp only [List.length_nil] at hu
    omega
  | cons pair rest ih =>
    rcases pair with ⟨d, packed⟩
    rw [block, Bool.and_eq_true] at hb
    intro R hl hu
    rw [List.length_cons] at hu
    by_cases he : R = lo
    · subst R
      exact ⟨d, packed, hb.1⟩
    · exact ih (lo + 1) hb.2 R (by omega) (by omega)

theorem entry_of_upto (R d packed n q : ℕ) (h : upto R d packed n = true)
    (hl : 1 ≤ q) (hu : q ≤ n) : entry R d packed q = true := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [upto, Bool.and_eq_true] at h
    rcases eq_or_lt_of_le hu with he | he
    · subst q
      exact h.2
    · exact ih h.1 (by omega)

theorem check_of_entry (R q D d packed : ℕ) (hq : 2 ≤ q) (hn : ¬ Exceptional R q)
    (hd : R^3 < 4*D^2) (hc : D < q*R) (he : entry R d packed q = true) :
    check R q d (packed / 8^q % 8) = true := by
  have hl : ¬ q < 2 := by omega
  have hu : ¬ 4 * (q * R - 1)^2 ≤ R^3 := by
    have hs := Nat.pow_le_pow_left (show D ≤ q * R - 1 by omega) 2
    omega
  simpa only [entry, decide_eq_false hl, decide_eq_false hu, decide_eq_false hn,
    Bool.false_or] using he

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KDelta.Finite
