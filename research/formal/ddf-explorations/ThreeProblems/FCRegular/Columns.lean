import FCRegular.MaskChart

/-!
# Twelve-bit incidence columns for rooted color checks

Each column records the twelve blocks containing its vertex. A second column
records their complements. Intersections of two or three columns count the
required degree and codegree. Three four-bit lookups compute a population
count on a twelve-bit word.
-/

namespace ThreeProblems.FCRegular.Columns

open ThreeProblems.FCRegular.Triangle ThreeProblems.FCRegular.Fingerprint

set_option maxHeartbeats 18000000
set_option maxRecDepth 65536

def word (p : ℕ → Bool) : List ℕ → ℕ
  | [] => 0
  | m::ms => Nat.bit (p m) (word p ms)

def pop : ℕ → ℕ → ℕ
  | 0,_ => 0
  | n+1,w => (w.testBit 0).toNat + pop n (w>>>1)

def nibble (w : ℕ) := (0x4332322132212110 >>> (4*(w%16)))%16

def population (w : ℕ) := nibble w+nibble (w>>>4)+nibble (w>>>8)

private theorem pop_table : ∀ w : Fin 4096, population w = pop 12 w := by decide +kernel

private theorem pop_word (p : ℕ → Bool) (s : List ℕ) :
    pop s.length (word p s) = s.countP p := by
  induction s with
  | nil => rfl
  | cons m s ih =>
    change ((Nat.bit (p m) (word p s)).testBit 0).toNat + pop s.length ((Nat.bit (p m) (word p s))>>>1) = _
    rw [Nat.testBit_bit_zero,Nat.bit_shiftRight_one,ih,List.countP_cons]
    cases p m <;> simp [Nat.add_comm]

private theorem and_bits (a b : Bool) (x y : ℕ) :
    Nat.bit a x &&& Nat.bit b y = Nat.bit (a&&b) (x&&&y) := by
  apply Nat.eq_of_testBit_eq
  intro n
  cases n <;> simp only [Nat.testBit_and,Nat.testBit_bit_zero,Nat.testBit_bit_succ]

private theorem and_word (p q : ℕ → Bool) (s : List ℕ) :
    word p s &&& word q s = word (fun m => p m && q m) s := by
  induction s with
  | nil => simp [word]
  | cons m s ih => simp only [word,and_bits,ih]

def field (w : ℕ) (v : Fin 10) (neg : Bool) :=
  (w >>> (24*v.val+12*neg.toNat))%4096

def bits (v : Fin 10) (neg : Bool) (m : ℕ) :=
  match neg with
  | true => !m.testBit v
  | false => m.testBit v

def vertices : List (Fin 10) := [0,1,2,3,4,5,6,7,8,9]

def observed (s : List ℕ) (w : ℕ) : Bool :=
  decide (s.length=12) && vertices.all fun v =>
    decide (field w v false = word (bits v false) s) &&
    decide (field w v true = word (bits v true) s)

private theorem fields {s : List ℕ} {w : ℕ} (h : observed s w = true)
    (v : Fin 10) (n : Bool) : field w v n = word (bits v n) s := by
  simp only [observed,Bool.and_eq_true,List.all_eq_true,decide_eq_true_eq] at h
  have hv : v ∈ vertices := by fin_cases v <;> decide
  cases n
  · exact (h.2 v hv).1
  · exact (h.2 v hv).2

def degree (w : ℕ) (i u : Fin 10) := population (field w i true &&& field w u false)

def pair (w : ℕ) (i u v : Fin 10) := population ((field w i true &&& field w u false) &&& field w v false)

theorem degree_eq {s : List ℕ} {w : ℕ} (h : observed s w = true) (i v : Fin 10) :
    degree w i v = rawDegree s i v := by
  have len : s.length = 12 := by
    have hh := h
    simp only [observed,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1
  have bound : field w i true &&& field w v false < 4096 :=
    lt_of_le_of_lt Nat.and_le_left (Nat.mod_lt _ (by decide))
  unfold degree
  rw [pop_table (⟨_,bound⟩ : Fin 4096)]
  simp only [fields h,and_word,←len,pop_word,rawDegree,bits]

theorem pair_eq {s : List ℕ} {w : ℕ} (h : observed s w = true) (i u v : Fin 10) :
    pair w i u v = rawPair s i u v := by
  have len : s.length = 12 := by
    have hh := h
    simp only [observed,Bool.and_eq_true,decide_eq_true_eq] at hh
    exact hh.1
  have bound : (field w i true &&& field w u false) &&& field w v false < 4096 :=
    lt_of_le_of_lt Nat.and_le_right (Nat.mod_lt _ (by decide))
  unfold pair
  rw [pop_table (⟨_,bound⟩ : Fin 4096)]
  simp only [fields h,and_word,←len,pop_word,rawPair,bits]

end ThreeProblems.FCRegular.Columns
