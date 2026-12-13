import Mathlib

/-!
# Three unit fractions and the six residues modulo 840

The denominator witnesses below give Mordell's classical congruence reduction.
The exact complement of the modular tests consists of the squares of units
modulo 840. An exceptional residue describes the reach of these tests.
Individual inputs in each of the six progressions can still have solutions.

The two nonsquare residues modulo 5 require a split modulo 4. The residue 4
modulo 5 is itself a square, and three exceptional classes reduce to it.
-/

namespace DDF.FrontierDiscovery.ErdosStrausAndEgyptianFractionObstructions

/-- The three denominators are positive and may coincide. -/
def HasErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ 0 < y ∧ 0 < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

/-! ## Positivity and scaling -/

/-- A zero target cannot satisfy the cleared equation with positive denominators. -/
theorem not_has_zero : ¬ HasErdosStraus 0 := by
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have hp : 0 < 4 * x * y * z := by positivity
  simp only [Nat.zero_mul] at h
  omega

/-- Three unit fractions sum to at most three. -/
theorem not_has_one : ¬ HasErdosStraus 1 := by
  rintro ⟨x, y, z, hx, hy, hz, h⟩
  have h₁ : y * z ≤ x * (y * z) := Nat.le_mul_of_pos_left _ hx
  have h₂ : x * z ≤ y * (x * z) := Nat.le_mul_of_pos_left _ hy
  have h₃ : x * y ≤ z * (x * y) := Nat.le_mul_of_pos_left _ hz
  have hp : 0 < x * y * z := by positivity
  nlinarith

/-- Multiply each denominator by the same positive integer. -/
theorem has_mul {d : ℕ} (hd : HasErdosStraus d) (k : ℕ) (hk : 0 < k) :
    HasErdosStraus (d * k) := by
  obtain ⟨x, y, z, hx, hy, hz, h⟩ := hd
  refine ⟨x * k, y * k, z * k, by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (4 * x * y * z) * k ^ 3 := by ring
    _ = (d * (y * z + x * z + x * y)) * k ^ 3 := by rw [h]
    _ = _ := by ring

/-- Divisor reduction for positive targets, including the case of equality. -/
theorem has_of_dvd {d n : ℕ} (hd : HasErdosStraus d) (hdiv : d ∣ n) (hn : 0 < n) :
    HasErdosStraus n := by
  obtain ⟨k, rfl⟩ := hdiv
  exact has_mul hd k (Nat.pos_of_mul_pos_left hn)

/-- Positivity is the exact missing hypothesis in unrestricted divisor reduction. -/
theorem has_iff_pos_of_soluble_divisor {d n : ℕ} (hd : HasErdosStraus d) (hdiv : d ∣ n) :
    HasErdosStraus n ↔ 0 < n := by
  constructor
  · intro h
    by_contra! hz
    exact not_has_zero ((Nat.eq_zero_of_le_zero hz) ▸ h)
  · exact has_of_dvd hd hdiv

/-! ## Explicit congruence families -/

theorem has_two : HasErdosStraus 2 :=
  ⟨1, 2, 2, by decide, by decide, by decide, by decide⟩

theorem has_three : HasErdosStraus 3 :=
  ⟨1, 6, 6, by decide, by decide, by decide, by decide⟩

theorem has_of_even {n : ℕ} (hn : 0 < n) (h : n % 2 = 0) : HasErdosStraus n :=
  has_of_dvd has_two (Nat.dvd_of_mod_eq_zero h) hn

theorem has_of_zero_mod_three {n : ℕ} (hn : 0 < n) (h : n % 3 = 0) : HasErdosStraus n :=
  has_of_dvd has_three (Nat.dvd_of_mod_eq_zero h) hn

/-- For n = 3k + 2, subtract 1/n and split the remaining 3/n. -/
theorem has_three_mul_add_two (k : ℕ) : HasErdosStraus (3 * k + 2) := by
  let n := 3 * k + 2
  refine ⟨n, k + 1, n * (k + 1), by dsimp [n]; positivity, by omega,
    by dsimp [n]; positivity, ?_⟩
  dsimp [n]
  ring

theorem has_of_two_mod_three {n : ℕ} (h : n % 3 = 2) : HasErdosStraus n := by
  convert has_three_mul_add_two (n / 3) using 1
  omega

/-- For n = 4k + 3, subtract 1/(k+1) and bisect the remaining unit fraction. -/
theorem has_four_mul_add_three (k : ℕ) : HasErdosStraus (4 * k + 3) := by
  let b := 2 * (4 * k + 3) * (k + 1)
  refine ⟨k + 1, b, b, by omega, by dsimp [b]; positivity, by dsimp [b]; positivity, ?_⟩
  dsimp [b]
  ring

theorem has_of_three_mod_four {n : ℕ} (h : n % 4 = 3) : HasErdosStraus n := by
  convert has_four_mul_add_three (n / 4) using 1
  omega

/-- For n = 8k + 5, the last two terms sum to 3/(2n(k+1)). -/
theorem has_eight_mul_add_five (k : ℕ) : HasErdosStraus (8 * k + 5) := by
  let b := (8 * k + 5) * (k + 1)
  refine ⟨2 * (k + 1), b, 2 * b, by positivity, by dsimp [b]; positivity,
    by dsimp [b]; positivity, ?_⟩
  dsimp [b]
  ring

theorem has_of_five_mod_eight {n : ℕ} (h : n % 8 = 5) : HasErdosStraus n := by
  convert has_eight_mul_add_five (n / 8) using 1
  omega

/-- With first denominator 5c, clear the other two terms over 5bcn.
The resulting condition is linear in b when n and c are fixed. -/
theorem has_of_five_split {n b c : ℕ} (hn : 0 < n) (hb : 0 < b) (hc : 0 < c)
    (h : 20 * b * c = n * b + n + c) : HasErdosStraus n := by
  refine ⟨5 * c, 5 * c * b, 5 * b * n, by positivity, by positivity, by positivity, ?_⟩
  calc
    _ = (20 * b * c) * (25 * b * c * n) := by ring
    _ = (n * b + n + c) * (25 * b * c * n) := by rw [h]
    _ = _ := by ring

/-- Here n + c = 7b and 20c = n + 7. -/
theorem has_twenty_mul_add_thirteen (k : ℕ) : HasErdosStraus (20 * k + 13) :=
  has_of_five_split (b := 3 * k + 2) (c := k + 1)
    (by positivity) (by positivity) (by positivity) (by ring)

/-- Here n + c = 3b and 20c = n + 3. -/
theorem has_twenty_mul_add_seventeen (k : ℕ) : HasErdosStraus (20 * k + 17) :=
  has_of_five_split (b := 7 * k + 6) (c := k + 1)
    (by positivity) (by positivity) (by positivity) (by ring)

/-- The parity and mod-4 families handle the other lifts of 2 and 3 modulo 5. -/
theorem has_of_two_or_three_mod_five {n : ℕ} (h : n % 5 = 2 ∨ n % 5 = 3) :
    HasErdosStraus n := by
  have table : ∀ r : Fin 20, r.val % 5 = 2 ∨ r.val % 5 = 3 →
      r.val % 2 = 0 ∨ r.val % 4 = 3 ∨ r.val = 13 ∨ r.val = 17 := by decide
  have cases := table ⟨n % 20, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 20),
    Nat.mod_mod_of_dvd n (by decide : 2 ∣ 20), Nat.mod_mod_of_dvd n (by decide : 4 ∣ 20)] at cases
  rcases cases h with h₂ | h₄ | h₁₃ | h₁₇
  · exact has_of_even (by omega) h₂
  · exact has_of_three_mod_four h₄
  · convert has_twenty_mul_add_thirteen (n / 20) using 1
    omega
  · convert has_twenty_mul_add_seventeen (n / 20) using 1
    omega

/-- After subtracting the first unit fraction, the remaining equation has the
form r/q = 1/u + 1/v. Its positive solutions correspond to factorizations
of q² whose two factors are both congruent to -q modulo r. -/
theorem two_unit_fractions_iff_factor_pair {r q : ℕ} (hr : 0 < r) (hq : 0 < q) :
    (∃ u v : ℕ, 0 < u ∧ 0 < v ∧ r * u * v = q * (u + v)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = q ^ 2 ∧ r ∣ a + q ∧ r ∣ b + q := by
  constructor
  · rintro ⟨u, v, hu, hv, h⟩
    have h₁ : q < r * u := by
      have : q * v < (r * u) * v := by nlinarith only [h, Nat.mul_pos hq hu]
      exact Nat.lt_of_mul_lt_mul_right this
    have h₂ : q < r * v := by
      have : q * u < (r * v) * u := by nlinarith only [h, Nat.mul_pos hq hv]
      exact Nat.lt_of_mul_lt_mul_right this
    let a := r * u - q
    let b := r * v - q
    have ha : a + q = r * u := Nat.sub_add_cancel h₁.le
    have hb : b + q = r * v := Nat.sub_add_cancel h₂.le
    refine ⟨a, b, Nat.sub_pos_of_lt h₁, Nat.sub_pos_of_lt h₂, ?_, ⟨u, ha⟩, ⟨v, hb⟩⟩
    have prod := congrArg₂ (· * ·) ha hb
    have sum := congrArg (fun t : ℕ => q * t) (congrArg₂ (· + ·) ha hb)
    nlinarith only [prod, sum, congrArg (fun t : ℕ => r * t) h]
  · rintro ⟨a, b, _, _, hab, ⟨u, hu⟩, ⟨v, hv⟩⟩
    have h₁ : 0 < u := Nat.pos_of_mul_pos_left (hu ▸ (by omega : 0 < a + q))
    have h₂ : 0 < v := Nat.pos_of_mul_pos_left (hv ▸ (by omega : 0 < b + q))
    refine ⟨u, v, h₁, h₂, ?_⟩
    apply Nat.eq_of_mul_eq_mul_left hr
    have prod := congrArg₂ (· * ·) hu hv
    have sum := congrArg (fun t : ℕ => q * t) (congrArg₂ (· + ·) hu hv)
    nlinarith only [prod, sum, hab]

/-- For a prescribed first denominator x with positive residual numerator r,
the remaining search is a divisor problem for (nx)². Both divisibilities are
retained, so the criterion also applies when the residual fraction is unreduced. -/
theorem fixed_first_denominator_iff_factor_pair {n x r : ℕ} (hn : 0 < n) (hx : 0 < x)
    (hr : 0 < r) (h : n + r = 4 * x) :
    (∃ y z : ℕ, 0 < y ∧ 0 < z ∧ 4 * x * y * z = n * (y * z + x * z + x * y)) ↔
      ∃ a b : ℕ, 0 < a ∧ 0 < b ∧ a * b = (n * x) ^ 2 ∧
        r ∣ a + n * x ∧ r ∣ b + n * x := by
  rw [← two_unit_fractions_iff_factor_pair hr (Nat.mul_pos hn hx)]
  constructor <;> rintro ⟨y, z, hy, hz, heq⟩ <;> refine ⟨y, z, hy, hz, ?_⟩ <;>
    nlinarith only [heq, congrArg (fun t : ℕ => t * y * z) h]

/-- Subtract 1/(2n). The remaining numerator 7 splits over u and v
exactly when 7uv = 2n(u+v). -/
theorem has_of_seven_split {n u v : ℕ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v)
    (h : 7 * u * v = 2 * n * (u + v)) : HasErdosStraus n := by
  refine ⟨2 * n, u, v, by positivity, hu, hv, ?_⟩
  nlinarith [congrArg (fun t : ℕ => n * t) h]

/-- The three splits use 7u - 2n equal to 1, 4 and 2, respectively. -/
theorem has_seven_mul_add_three (k : ℕ) : HasErdosStraus (7 * k + 3) :=
  has_of_seven_split (u := 2 * k + 1) (v := 2 * (7 * k + 3) * (2 * k + 1))
    (by positivity) (by positivity) (by positivity) (by ring)

theorem has_seven_mul_add_five (k : ℕ) : HasErdosStraus (7 * k + 5) :=
  has_of_seven_split (u := 2 * (k + 1)) (v := (7 * k + 5) * (k + 1))
    (by positivity) (by positivity) (by positivity) (by ring)

theorem has_seven_mul_add_six (k : ℕ) : HasErdosStraus (7 * k + 6) :=
  has_of_seven_split (u := 2 * (k + 1)) (v := (7 * k + 6) * (2 * (k + 1)))
    (by positivity) (by positivity) (by positivity) (by ring)

theorem has_of_three_five_or_six_mod_seven {n : ℕ}
    (h : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) : HasErdosStraus n := by
  rcases h with h | h | h
  · convert has_seven_mul_add_three (n / 7) using 1
    omega
  · convert has_seven_mul_add_five (n / 7) using 1
    omega
  · convert has_seven_mul_add_six (n / 7) using 1
    omega

/-! ## Local square conditions and the master reduction -/

/-- The least nonnegative representatives of the six exceptional progressions. -/
def exceptionalResidues : Finset ℕ := {1, 121, 169, 289, 361, 529}

/-- The local conditions at the four relatively prime factors of 840. -/
theorem mem_exceptional_iff_local (n : ℕ) :
    n % 840 ∈ exceptionalResidues ↔
      n % 8 = 1 ∧ n % 3 = 1 ∧ (n % 5 = 1 ∨ n % 5 = 4) ∧
        (n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) := by
  have table : ∀ r : Fin 840, r.val ∈ exceptionalResidues ↔
      r.val % 8 = 1 ∧ r.val % 3 = 1 ∧ (r.val % 5 = 1 ∨ r.val % 5 = 4) ∧
        (r.val % 7 = 1 ∨ r.val % 7 = 2 ∨ r.val % 7 = 4) := by
    decide +kernel
  simpa only [Nat.mod_mod_of_dvd n (by decide : 8 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 3 ∣ 840), Nat.mod_mod_of_dvd n (by decide : 5 ∣ 840),
    Nat.mod_mod_of_dvd n (by decide : 7 ∣ 840)] using
    table ⟨n % 840, Nat.mod_lt _ (by decide)⟩

private theorem has_of_not_one_mod_eight {n : ℕ} (hn : 0 < n) (h : n % 8 ≠ 1) :
    HasErdosStraus n := by
  have table : ∀ r : Fin 8, r.val ≠ 1 → r.val % 2 = 0 ∨ r.val % 4 = 3 ∨ r.val = 5 := by
    decide
  have cases := table ⟨n % 8, Nat.mod_lt _ (by decide)⟩ h
  simp only [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)] at cases
  rcases cases with he | hf | he
  · exact has_of_even hn he
  · exact has_of_three_mod_four hf
  · exact has_of_five_mod_eight he

/-- Outside the six residues a specific congruence family always applies. -/
theorem has_of_not_mem_exceptional {n : ℕ} (hn : 2 ≤ n)
    (h : n % 840 ∉ exceptionalResidues) : HasErdosStraus n := by
  have hp : 0 < n := by omega
  by_cases h₈ : n % 8 = 1
  · by_cases h₃ : n % 3 = 1
    · by_cases h₅ : n % 5 = 1 ∨ n % 5 = 4
      · have h₇ : ¬ (n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :=
          fun hs => h ((mem_exceptional_iff_local n).2 ⟨h₈, h₃, h₅, hs⟩)
        by_cases hz : n % 7 = 0
        · exact has_of_dvd (d := 7) (has_of_three_mod_four (by decide))
            (Nat.dvd_of_mod_eq_zero hz) hp
        · exact has_of_three_five_or_six_mod_seven (by omega)
      · by_cases hz : n % 5 = 0
        · exact has_of_dvd (d := 5) (has_of_two_mod_three (by decide))
            (Nat.dvd_of_mod_eq_zero hz) hp
        · exact has_of_two_or_three_mod_five (by omega)
    · by_cases hz : n % 3 = 0
      · exact has_of_zero_mod_three hp hz
      · exact has_of_two_mod_three (by omega)
  · exact has_of_not_one_mod_eight hp h₈

/-- Mordell's mod-840 reduction, stated for every natural denominator at least two. -/
theorem erdos_straus_reduces_to_six_residues_mod_840 (n : ℕ) (hn : 2 ≤ n) :
    HasErdosStraus n ∨ n % 840 ∈ ({1, 121, 169, 289, 361, 529} : Finset ℕ) := by
  by_cases h : n % 840 ∈ exceptionalResidues
  · exact Or.inr h
  · exact Or.inl (has_of_not_mem_exceptional hn h)

/-- Exactly 834 residues in one period carry unconditional certificates from this sieve. -/
theorem coverage_card :
    exceptionalResidues.card = 6 ∧ ((Finset.range 840) \ exceptionalResidues).card = 834 := by
  have hs : exceptionalResidues ⊆ Finset.range 840 := by
    intro r hr
    simp only [exceptionalResidues, Finset.mem_insert, Finset.mem_singleton] at hr
    exact Finset.mem_range.mpr (by omega)
  have hc : exceptionalResidues.card = 6 := by decide
  exact ⟨hc, by rw [Finset.card_sdiff_of_subset hs, Finset.card_range, hc]⟩

open Classical in
/-- In every window of 840 consecutive eligible inputs, at least 834 have
solutions. This count allows extra solutions inside the six exceptional classes. -/
theorem soluble_count_in_window (B : ℕ) (hB : 2 ≤ B) :
    834 ≤ ((Finset.Ico B (B + 840)).filter HasErdosStraus).card := by
  let window := Finset.Ico B (B + 840)
  have bound : (window.filter fun n => ¬ HasErdosStraus n).card ≤ exceptionalResidues.card := by
    apply Finset.card_le_card_of_injOn (fun n => n % 840)
    · intro n hn
      obtain ⟨hw, hns⟩ := Finset.mem_filter.mp hn
      have hlo := (Finset.mem_Ico.mp hw).1
      exact (erdos_straus_reduces_to_six_residues_mod_840 n (by omega)).resolve_left hns
    · intro n hn m hm heq
      have ⟨hn₁, hn₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hn).1
      have ⟨hm₁, hm₂⟩ := Finset.mem_Ico.mp (Finset.mem_filter.mp hm).1
      change n % 840 = m % 840 at heq
      omega
  have total := window.card_filter_add_card_filter_not HasErdosStraus
  have hw : window.card = 840 := by simp [window]
  change 834 ≤ (window.filter HasErdosStraus).card
  rw [coverage_card.1] at bound
  omega

/-- Restricting to 4 modulo 5 leaves exactly three exceptional representatives. -/
theorem four_mod_five_exceptional_iff {n : ℕ} (h : n % 5 = 4) :
    n % 840 ∈ exceptionalResidues ↔ n % 840 ∈ ({169, 289, 529} : Finset ℕ) := by
  have hr : (n % 840) % 5 = 4 := by rwa [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 840)]
  simp only [exceptionalResidues, Finset.mem_insert, Finset.mem_singleton]
  omega

theorem four_mod_five_reduction {n : ℕ} (h : n % 5 = 4) :
    HasErdosStraus n ∨ n % 840 ∈ ({169, 289, 529} : Finset ℕ) :=
  (erdos_straus_reduces_to_six_residues_mod_840 n (by omega)).imp_right
    (four_mod_five_exceptional_iff h).mp

/-! ## Coprime squares, the fundamental period, and prime reduction -/

/-- Each exceptional representative is an actual square of an integer coprime to 840.
Conversely, taking the square of any unit lands in that six-element set. -/
theorem mem_exceptional_iff_unit_square (n : ℕ) :
    n % 840 ∈ exceptionalResidues ↔
      ∃ a : ℕ, Nat.Coprime a 840 ∧ a ^ 2 % 840 = n % 840 := by
  constructor
  · intro h
    simp only [exceptionalResidues, Finset.mem_insert, Finset.mem_singleton] at h
    rcases h with h | h | h | h | h | h
    all_goals rw [h]
    · exact ⟨1, by decide, by decide⟩
    · exact ⟨11, by decide, by decide⟩
    · exact ⟨13, by decide, by decide⟩
    · exact ⟨17, by decide, by decide⟩
    · exact ⟨19, by decide, by decide⟩
    · exact ⟨23, by decide, by decide⟩
  · rintro ⟨a, ha, heq⟩
    have table : ∀ r : Fin 840, Nat.Coprime r.val 840 →
        r.val ^ 2 % 840 ∈ exceptionalResidues := by decide +kernel
    rw [← heq, Nat.pow_mod]
    apply table ⟨a % 840, Nat.mod_lt _ (by decide)⟩
    change (a % 840).gcd 840 = 1
    rw [← Nat.gcd_rec 840 a, Nat.gcd_comm]
    exact ha

/-- The sieve has fundamental period 840. Translation must preserve both
1 and 289, and these two tests already force a zero shift modulo 840. -/
theorem period_iff_dvd (t : ℕ) :
    (∀ n : ℕ, (n + t) % 840 ∈ exceptionalResidues ↔ n % 840 ∈ exceptionalResidues) ↔
      840 ∣ t := by
  constructor
  · intro h
    have h₁ := (h 1).2 (by decide)
    have h₂ := (h 289).2 (by decide)
    have detect : ∀ s : Fin 840, (1 + s.val) % 840 ∈ exceptionalResidues →
        (289 + s.val) % 840 ∈ exceptionalResidues → s.val = 0 := by decide +kernel
    apply Nat.dvd_of_mod_eq_zero
    apply detect ⟨t % 840, Nat.mod_lt _ (by decide)⟩
    · simpa only [Nat.add_mod_mod] using h₁
    · simpa only [Nat.add_mod_mod] using h₂
  · rintro ⟨k, rfl⟩ n
    simp

/-- It suffices to solve the prime inputs in the six exceptional progressions. -/
theorem conjecture_iff_exceptional_primes :
    (∀ n : ℕ, 2 ≤ n → HasErdosStraus n) ↔
      ∀ p : ℕ, Nat.Prime p → p % 840 ∈ exceptionalResidues → HasErdosStraus p := by
  constructor
  · exact fun h p hp _ => h p hp.two_le
  · intro h n hn
    obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
    apply has_of_dvd _ hd (by omega)
    rcases erdos_straus_reduces_to_six_residues_mod_840 p hp.two_le with hs | hr
    · exact hs
    · exact h p hp hr

/-- If every prime divisor is 1 modulo 5, so is their product, with multiplicity. -/
private theorem one_mod_five_of_prime_factors (n : ℕ)
    (h : ∀ p : ℕ, Nat.Prime p → p ∣ n → p % 5 = 1) : n % 5 = 1 := by
  induction n using induction_on_primes with
  | zero => exact False.elim (by have := h 5 (by decide) (dvd_zero _); omega)
  | one => decide
  | prime_mul p a hp ih =>
    have h₁ := h p hp (dvd_mul_right _ _)
    have h₂ := ih (fun q hq hd => h q hq (dvd_mul_of_dvd_right hd p))
    rw [Nat.mul_mod, h₁, h₂]

/-- The full 4 modulo 5 assertion is equivalent to its restriction to primes in
three specific progressions. A composite with residue 4 must have a prime
factor whose residue is different from 1. -/
theorem four_mod_five_iff_three_prime_classes :
    (∀ n : ℕ, n % 5 = 4 → HasErdosStraus n) ↔
      ∀ p : ℕ, Nat.Prime p → p % 840 ∈ ({169, 289, 529} : Finset ℕ) → HasErdosStraus p := by
  constructor
  · intro h p _ hr
    apply h
    rw [← Nat.mod_mod_of_dvd p (by decide : 5 ∣ 840)]
    simp only [Finset.mem_insert, Finset.mem_singleton] at hr
    rcases hr with hr | hr | hr <;> rw [hr]
  · intro h n hn
    by_contra hns
    have h₁ := one_mod_five_of_prime_factors n fun p hp hd => by
      have hps : ¬ HasErdosStraus p := fun hs => hns (has_of_dvd hs hd (by omega))
      have hr := (erdos_straus_reduces_to_six_residues_mod_840 p hp.two_le).resolve_left hps
      rcases ((mem_exceptional_iff_local p).mp hr).2.2.1 with h₁ | h₄
      · exact h₁
      · exact False.elim (hps (h p hp ((four_mod_five_exceptional_iff h₄).mp hr)))
    omega

/-- Even an exceptional progression contains arbitrarily large soluble inputs.
The fixed soluble factor 29 divides 841, and 841 acts as 1 modulo 840. -/
theorem arbitrarily_large_soluble_in_residue (r B : ℕ) :
    ∃ n : ℕ, B < n ∧ n % 840 = r % 840 ∧ HasErdosStraus n := by
  let k := 840 * (B + 1) + r
  refine ⟨841 * k, ?_, ?_, ?_⟩
  · dsimp [k]
    omega
  · dsimp [k]
    omega
  · apply has_of_dvd (d := 29) (has_of_two_mod_three (by decide))
    · exact ⟨29 * k, by ring⟩
    · dsimp [k]
      positivity

/-- The first exceptional prime is 1009, and its membership coexists with
a three-term decomposition. All earlier exceptional inputs above one are composite. -/
theorem first_exceptional_prime :
    (∀ p : ℕ, Nat.Prime p → p % 840 ∈ exceptionalResidues → 1009 ≤ p) ∧
      (Nat.Prime 1009 ∧ 1009 % 840 ∈ exceptionalResidues ∧ HasErdosStraus 1009) := by
  constructor
  · intro p hp hr
    by_contra! hlt
    simp only [exceptionalResidues, Finset.mem_insert, Finset.mem_singleton] at hr
    have cases : p = 1 ∨ p = 121 ∨ p = 169 ∨ p = 289 ∨ p = 361 ∨ p = 529 ∨
        p = 841 ∨ p = 961 := by omega
    rcases cases with h | h | h | h | h | h | h | h <;> subst p <;> norm_num at hp
  · exact ⟨by norm_num, by decide, 260, 10090, 52468, by decide, by decide, by decide, by decide⟩

/-! ## Strict distinct-denominator Erdős-Straus decompositions -/

/-- The three denominators are positive and strictly increasing (`0 < x < y < z`),
closing the repeated-denominator relaxation of `HasErdosStraus`. -/
def HasDistinctErdosStraus (n : ℕ) : Prop :=
  ∃ x y z : ℕ, 0 < x ∧ x < y ∧ y < z ∧
    4 * x * y * z = n * (y * z + x * z + x * y)

theorem has_of_hasDistinct {n : ℕ} (h : HasDistinctErdosStraus n) : HasErdosStraus n := by
  obtain ⟨x, y, z, hx, hxy, hyz, heq⟩ := h
  exact ⟨x, y, z, hx, by omega, by omega, heq⟩

theorem not_hasDistinct_zero : ¬ HasDistinctErdosStraus 0 :=
  fun h => not_has_zero (has_of_hasDistinct h)

theorem not_hasDistinct_one : ¬ HasDistinctErdosStraus 1 :=
  fun h => not_has_one (has_of_hasDistinct h)

/-- Exact sharp boundary for distinct unit fractions: the three smallest distinct unit
fractions satisfy `1 + 1 / 2 + 1 / 3 = 11 / 6 < 2 = 4 / 2`, so `n = 2` has no
distinct-denominator decomposition even though `4 / 2 = 1 / 1 + 1 / 2 + 1 / 2`. -/
theorem not_hasDistinct_two : ¬ HasDistinctErdosStraus 2 := by
  rintro ⟨x, y, z, hx, hxy, hyz, h⟩
  have h1 : 1 ≤ x := by omega
  have h2 : 2 ≤ y := by omega
  have h3 : 3 ≤ z := by omega
  have hp : 0 < x * y * z := by positivity
  have t1 : 6 * (y * z) ≤ 6 * (x * y * z) := by nlinarith
  have t2 : 6 * (x * z) ≤ 3 * (x * y * z) := by nlinarith
  have t3 : 6 * (x * y) ≤ 2 * (x * y * z) := by nlinarith
  nlinarith

/-- Explicit distinct decomposition `4 / 3 = 1 / 1 + 1 / 4 + 1 / 12`. -/
theorem hasDistinct_three : HasDistinctErdosStraus 3 :=
  ⟨1, 4, 12, by decide, by decide, by decide, by decide⟩

/-- Explicit distinct decomposition `4 / 4 = 1 / 2 + 1 / 3 + 1 / 6`. -/
theorem hasDistinct_four : HasDistinctErdosStraus 4 :=
  ⟨2, 3, 6, by decide, by decide, by decide, by decide⟩

/-- Scaling all three denominators by a positive factor preserves strict ordering. -/
theorem hasDistinct_mul {d : ℕ} (hd : HasDistinctErdosStraus d) (k : ℕ) (hk : 0 < k) :
    HasDistinctErdosStraus (d * k) := by
  obtain ⟨x, y, z, hx, hxy, hyz, h⟩ := hd
  refine ⟨x * k, y * k, z * k, by positivity, Nat.mul_lt_mul_of_pos_right hxy hk,
    Nat.mul_lt_mul_of_pos_right hyz hk, ?_⟩
  calc
    _ = (4 * x * y * z) * k ^ 3 := by ring
    _ = (d * (y * z + x * z + x * y)) * k ^ 3 := by rw [h]
    _ = _ := by ring

/-- Divisor reduction for distinct-denominator solutions on positive targets. -/
theorem hasDistinct_of_dvd {d n : ℕ} (hd : HasDistinctErdosStraus d) (hdiv : d ∣ n) (hn : 0 < n) :
    HasDistinctErdosStraus n := by
  obtain ⟨k, rfl⟩ := hdiv
  exact hasDistinct_mul hd k (Nat.pos_of_mul_pos_left hn)

/-- Any two-term distinct Egyptian decomposition `4 / n = 1 / x + 1 / y` (`0 < x < y`) splits
into three strictly distinct unit fractions via `1 / y = 1 / (y + 1) + 1 / (y * (y + 1))`. -/
theorem hasDistinct_of_two_unit_fractions {n x y : ℕ} (hx : 0 < x) (hxy : x < y)
    (h : 4 * x * y = n * (y + x)) : HasDistinctErdosStraus n := by
  refine ⟨x, y + 1, y * (y + 1), hx, by omega, by nlinarith, ?_⟩
  calc
    4 * x * (y + 1) * (y * (y + 1)) = (4 * x * y) * (y + 1) ^ 2 := by ring
    _ = (n * (y + x)) * (y + 1) ^ 2 := by rw [h]
    _ = n * ((y + 1) * (y * (y + 1)) + x * (y * (y + 1)) + x * (y + 1)) := by ring

/-- Strict splitting lemma for repeated even denominators: if `4 / n = 1 / x + 1 / (2m) + 1 / (2m)`
with `0 < x < m`, collapsing `2 / (2m) = 1 / m` and splitting `1 / m = 1 / (m + 1) + 1 / (m * (m + 1))`
produces three strictly increasing denominators. -/
theorem hasDistinct_of_has_with_strict_split {n x m : ℕ} (hx : 0 < x) (hxm : x < m)
    (h : 4 * x * (2 * m) * (2 * m) = n * ((2 * m) * (2 * m) + x * (2 * m) + x * (2 * m))) :
    HasDistinctErdosStraus n := by
  apply hasDistinct_of_two_unit_fractions hx hxm
  have hm : 0 < m := by omega
  have h4m : 0 < 4 * m := by positivity
  apply Nat.eq_of_mul_eq_mul_right h4m
  nlinarith only [h]

theorem hasDistinct_of_even {n : ℕ} (hn : 3 ≤ n) (h : n % 2 = 0) : HasDistinctErdosStraus n := by
  by_cases h4 : n % 4 = 0
  · exact hasDistinct_of_dvd hasDistinct_four (Nat.dvd_of_mod_eq_zero h4) (by omega)
  · have hneq : n = 4 * (n / 4) + 2 := by omega
    let m := n / 4
    have hm : 1 ≤ m := by dsimp [m]; omega
    rw [hneq]
    exact hasDistinct_of_two_unit_fractions (x := m + 1) (y := (2 * m + 1) * (m + 1))
      (by omega) (by nlinarith) (by ring)

theorem hasDistinct_of_zero_mod_three {n : ℕ} (hn : 0 < n) (h : n % 3 = 0) :
    HasDistinctErdosStraus n :=
  hasDistinct_of_dvd hasDistinct_three (Nat.dvd_of_mod_eq_zero h) hn

theorem hasDistinct_of_two_mod_three {n : ℕ} (hn : 3 ≤ n) (h : n % 3 = 2) :
    HasDistinctErdosStraus n := by
  have hneq : n = 3 * (n / 3) + 2 := by omega
  let k := n / 3
  have hk : 1 ≤ k := by dsimp [k]; omega
  rw [hneq]
  refine ⟨k + 1, 3 * k + 2, (3 * k + 2) * (k + 1), by omega, by omega, by nlinarith, ?_⟩
  ring

theorem hasDistinct_of_three_mod_four {n : ℕ} (h : n % 4 = 3) :
    HasDistinctErdosStraus n := by
  have hneq : n = 4 * (n / 4) + 3 := by omega
  rw [hneq]
  let k := n / 4
  exact hasDistinct_of_has_with_strict_split (x := k + 1) (m := (4 * k + 3) * (k + 1))
    (by omega) (by nlinarith) (by ring)

theorem hasDistinct_of_five_mod_eight {n : ℕ} (h : n % 8 = 5) :
    HasDistinctErdosStraus n := by
  have hneq : n = 8 * (n / 8) + 5 := by omega
  rw [hneq]
  let k := n / 8
  let b := (8 * k + 5) * (k + 1)
  refine ⟨2 * (k + 1), b, 2 * b, by omega, by dsimp [b]; nlinarith, by dsimp [b]; nlinarith, ?_⟩
  dsimp [b]
  ring

theorem hasDistinct_of_two_or_three_mod_five {n : ℕ} (hn : 3 ≤ n)
    (h : n % 5 = 2 ∨ n % 5 = 3) : HasDistinctErdosStraus n := by
  have table : ∀ r : Fin 20, r.val % 5 = 2 ∨ r.val % 5 = 3 →
      r.val % 2 = 0 ∨ r.val % 4 = 3 ∨ r.val = 13 ∨ r.val = 17 := by decide
  have cases := table ⟨n % 20, Nat.mod_lt _ (by decide)⟩
  simp only [Nat.mod_mod_of_dvd n (by decide : 5 ∣ 20),
    Nat.mod_mod_of_dvd n (by decide : 2 ∣ 20), Nat.mod_mod_of_dvd n (by decide : 4 ∣ 20)] at cases
  rcases cases h with h₂ | h₄ | h₁₃ | h₁₇
  · exact hasDistinct_of_even hn h₂
  · exact hasDistinct_of_three_mod_four h₄
  · have hneq : n = 20 * (n / 20) + 13 := by omega
    rw [hneq]
    let k := n / 20
    let b := 3 * k + 2
    let c := k + 1
    let m := 20 * k + 13
    refine ⟨5 * c, 5 * c * b, 5 * b * m, by dsimp [c]; omega, by dsimp [b, c]; nlinarith,
      by dsimp [b, c, m]; nlinarith, ?_⟩
    dsimp [b, c, m]
    ring
  · have hneq : n = 20 * (n / 20) + 17 := by omega
    rw [hneq]
    let k := n / 20
    let b := 7 * k + 6
    let c := k + 1
    let m := 20 * k + 17
    refine ⟨5 * c, 5 * c * b, 5 * b * m, by dsimp [c]; omega, by dsimp [b, c]; nlinarith,
      by dsimp [b, c, m]; nlinarith, ?_⟩
    dsimp [b, c, m]
    ring

theorem hasDistinct_of_three_five_or_six_mod_seven {n : ℕ}
    (h : n % 7 = 3 ∨ n % 7 = 5 ∨ n % 7 = 6) : HasDistinctErdosStraus n := by
  rcases h with h₃ | h₅ | h₆
  · by_cases hk : n / 7 = 0
    · have h3 : n = 3 := by omega
      rw [h3]
      exact hasDistinct_three
    · have hneq : n = 7 * (n / 7) + 3 := by omega
      rw [hneq]
      let k := n / 7
      have hk1 : 1 ≤ k := by omega
      refine ⟨2 * k + 1, 2 * (7 * k + 3), 2 * (7 * k + 3) * (2 * k + 1),
        by omega, by omega, by nlinarith, ?_⟩
      ring
  · by_cases hk0 : n / 7 = 0
    · have h5 : n = 5 := by omega
      rw [h5]
      exact ⟨2, 5, 10, by decide, by decide, by decide, by decide⟩
    · by_cases hk1 : n / 7 = 1
      · have h12 : n = 12 := by omega
        rw [h12]
        exact hasDistinct_of_dvd hasDistinct_four (by decide : 4 ∣ 12) (by decide)
      · have hneq : n = 7 * (n / 7) + 5 := by omega
        rw [hneq]
        let k := n / 7
        have hk2 : 2 ≤ k := by omega
        refine ⟨2 * (k + 1), 2 * (7 * k + 5), (7 * k + 5) * (k + 1),
          by omega, by omega, by nlinarith, ?_⟩
        ring
  · by_cases hk0 : n / 7 = 0
    · have h6 : n = 6 := by omega
      rw [h6]
      exact hasDistinct_of_dvd hasDistinct_three (by decide : 3 ∣ 6) (by decide)
    · have hneq : n = 7 * (n / 7) + 6 := by omega
      rw [hneq]
      let k := n / 7
      have hk1 : 1 ≤ k := by omega
      refine ⟨2 * (k + 1), 2 * (7 * k + 6), (7 * k + 6) * (2 * (k + 1)),
        by omega, by omega, by nlinarith, ?_⟩
      ring

private theorem hasDistinct_of_not_one_mod_eight {n : ℕ} (hn : 3 ≤ n) (h : n % 8 ≠ 1) :
    HasDistinctErdosStraus n := by
  have table : ∀ r : Fin 8, r.val ≠ 1 → r.val % 2 = 0 ∨ r.val % 4 = 3 ∨ r.val = 5 := by
    decide
  have cases := table ⟨n % 8, Nat.mod_lt _ (by decide)⟩ h
  simp only [Nat.mod_mod_of_dvd n (by decide : 2 ∣ 8),
    Nat.mod_mod_of_dvd n (by decide : 4 ∣ 8)] at cases
  rcases cases with he | hf | h5
  · exact hasDistinct_of_even hn he
  · exact hasDistinct_of_three_mod_four hf
  · exact hasDistinct_of_five_mod_eight h5

/-- Every integer `n ≥ 3` outside the six exceptional square residues modulo 840 admits a
strictly distinct three-term Egyptian fraction decomposition `4 / n = 1 / x + 1 / y + 1 / z`
with `0 < x < y < z`. -/
theorem hasDistinct_of_not_mem_exceptional {n : ℕ} (hn : 3 ≤ n)
    (h : n % 840 ∉ exceptionalResidues) : HasDistinctErdosStraus n := by
  have hp : 0 < n := by omega
  by_cases h₈ : n % 8 = 1
  · by_cases h₃ : n % 3 = 1
    · by_cases h₅ : n % 5 = 1 ∨ n % 5 = 4
      · have h₇ : ¬ (n % 7 = 1 ∨ n % 7 = 2 ∨ n % 7 = 4) :=
          fun hs => h ((mem_exceptional_iff_local n).2 ⟨h₈, h₃, h₅, hs⟩)
        by_cases hz : n % 7 = 0
        · exact hasDistinct_of_dvd (d := 7) (hasDistinct_of_three_mod_four (by decide))
            (Nat.dvd_of_mod_eq_zero hz) hp
        · exact hasDistinct_of_three_five_or_six_mod_seven (by omega)
      · by_cases hz : n % 5 = 0
        · exact hasDistinct_of_dvd (d := 5) (hasDistinct_of_five_mod_eight (by decide))
            (Nat.dvd_of_mod_eq_zero hz) hp
        · exact hasDistinct_of_two_or_three_mod_five hn (by omega)
    · by_cases hz : n % 3 = 0
      · exact hasDistinct_of_zero_mod_three hp hz
      · exact hasDistinct_of_two_mod_three hn (by omega)
  · exact hasDistinct_of_not_one_mod_eight hn h₈

/-- Strict distinct-denominator Mordell mod-840 reduction for every `n ≥ 3` (complementing
the sharp obstruction `not_hasDistinct_two`). -/
theorem erdos_straus_distinct_reduces_to_six_residues_mod_840 (n : ℕ) (hn : 3 ≤ n) :
    HasDistinctErdosStraus n ∨ n % 840 ∈ ({1, 121, 169, 289, 361, 529} : Finset ℕ) := by
  by_cases h : n % 840 ∈ exceptionalResidues
  · exact Or.inr h
  · exact Or.inl (hasDistinct_of_not_mem_exceptional hn h)

/-- The strict distinct-denominator Erdős-Straus conjecture for `n ≥ 3` reduces to primes
in the six exceptional progressions modulo 840. -/
theorem distinct_conjecture_iff_exceptional_primes :
    (∀ n : ℕ, 3 ≤ n → HasDistinctErdosStraus n) ↔
      ∀ p : ℕ, Nat.Prime p → p % 840 ∈ exceptionalResidues → HasDistinctErdosStraus p := by
  constructor
  · intro h p hp hr
    have hp3 : 3 ≤ p := by
      have h8 := ((mem_exceptional_iff_local p).mp hr).1
      have hp2 := hp.two_le
      omega
    exact h p hp3
  · intro h n hn
    by_cases hres : n % 840 ∈ exceptionalResidues
    · obtain ⟨p, hp, hd⟩ := Nat.exists_prime_and_dvd (n := n) (by omega)
      have hp3 : 3 ≤ p := by
        have h8 := ((mem_exceptional_iff_local n).mp hres).1
        have hp2 := hp.two_le
        by_contra hlt
        have hp2eq : p = 2 := by omega
        subst hp2eq
        obtain ⟨k, rfl⟩ := hd
        omega
      apply hasDistinct_of_dvd _ hd (by omega)
      rcases erdos_straus_distinct_reduces_to_six_residues_mod_840 p hp3 with hs | hr
      · exact hs
      · exact h p hp hr
    · exact hasDistinct_of_not_mem_exceptional hn hres

-- Check the foundational dependencies of every theorem declared in this module.
open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Unexpected foundation {dep} in {name}"

end DDF.FrontierDiscovery.ErdosStrausAndEgyptianFractionObstructions
