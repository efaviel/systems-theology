import Core.FiveOrder

namespace ThreeProblems.FivePrefix

open ThreeProblems.FiveOrder

def base : ℕ := 2^64

theorem base_pos : 0 < base := by decide

def appendDigit (v t : ℕ) := v*base + t%base

def coord (d e p w : ℕ → ℕ) (a : ℕ) : ℕ → ℕ
  | 0 => d a % base
  | 1 => appendDigit (d a % base) (e a)
  | 2 => appendDigit (appendDigit (d a % base) (e a)) (p a)
  | _ => appendDigit (appendDigit (appendDigit (d a % base) (e a)) (p a)) (w a)

def lo (r : ℕ) := r/4 * base^(3-r%4)
def hi (r : ℕ) := (r/4+1) * base^(3-r%4)

private def Inside (k v q : ℕ) : Prop :=
  v*base^k ≤ q ∧ q < (v+1)*base^k

private theorem start (q : ℕ) : Inside 0 q q := by simp [Inside]

private theorem shift {k v q : ℕ} (h : Inside k v q) (z : ℕ) : Inside (k+1) v (appendDigit q z) := by
  rcases h with ⟨h₁,h₂⟩
  constructor
  · calc v*base^(k+1) = (v*base^k)*base := by rw [pow_succ,Nat.mul_assoc]
         _ ≤ q*base := Nat.mul_le_mul_right _ h₁
         _ ≤ appendDigit q z := Nat.le_add_right _ _
  · calc appendDigit q z < q*base + base := Nat.add_lt_add_left (Nat.mod_lt _ base_pos) _
         _ = (q+1)*base := by rw [Nat.add_mul,one_mul]
         _ ≤ ((v+1)*base^k)*base := Nat.mul_le_mul_right _ (by omega)
         _ = (v+1)*base^(k+1) := by rw [pow_succ,Nat.mul_assoc]

theorem limits {d e p w : ℕ → ℕ} {a r : ℕ} (h : coord d e p w a (r%4) = r/4) :
    lo r ≤ coord d e p w a 3 ∧ coord d e p w a 3 < hi r := by
  generalize hx : r%4 = t at h
  have ht : t < 4 := hx ▸ Nat.mod_lt r (by decide)
  unfold lo hi
  rw [hx,← h]
  interval_cases t
  · exact shift (shift (shift (start _) _) _) _
  · exact shift (shift (start _) _) _
  · exact shift (start _) _
  · exact start _

/-- The computed prefix specifies a disjoint range of complete mathematical
keys. A row with a unique early digit can omit every subsequent calculation. -/
def rowOK (n : ℕ) (source sorted rank record d e p w : ℕ → ℕ) (i : ℕ) : Bool :=
  let a := sorted i
  let s := record i
  decide (rank i < n) && (sorted (rank i) == source i) &&
    (coord d e p w a (s%4) == s/4) &&
    (decide (n ≤ i+1) || decide (hi s ≤ lo (record (i+1))))

theorem separates {n : ℕ} {source sorted rank record d e p w : ℕ → ℕ}
    (h : Span (fun i => rowOK n source sorted rank record d e p w i = true) 0 n)
    {i j : ℕ} (hi' : i < n) (hj : j < n) (hd : d (source i) = d (source j))
    (he : e (source i) = e (source j)) (hp : p (source i) = p (source j))
    (hw : w (source i) = w (source j)) : source i = source j := by
  let val := fun i => coord d e p w (sorted i) 3
  have read (k : ℕ) (hk : k < n) := h k (Nat.zero_le _) hk
  have data (k : ℕ) (hk : k < n) : rank k < n ∧ sorted (rank k) = source k ∧
      (lo (record k) ≤ val k ∧ val k < hi (record k)) ∧
      (k+1 < n → hi (record k) ≤ lo (record (k+1))) := by
    have H := read k hk
    simp only [rowOK, Bool.and_eq_true, beq_iff_eq, decide_eq_true_eq, Bool.or_eq_true] at H
    exact ⟨H.1.1.1,H.1.1.2,limits H.1.2,by omega⟩
  have inc (k : ℕ) (hk : k+1 < n) : val k < val (k+1) := by
    obtain ⟨_,_,⟨_,lt⟩,next⟩ := data k (by omega)
    exact lt.trans_le ((next hk).trans (data (k+1) hk).2.2.1.1)
  have mono {a b : ℕ} (hab : a < b) (hb : b < n) : val a < val b := by
    induction b with
    | zero => omega
    | succ b ih =>
      by_cases heq : a = b
      · simpa [heq] using inc b hb
      · exact (ih (by omega) (by omega)).trans (inc b hb)
  obtain ⟨ha,h₁,_⟩ := data i hi'
  obtain ⟨hb,h₂,_⟩ := data j hj
  have hkey : val (rank i) = val (rank j) := by simp [val,h₁,h₂,coord,hd,he,hp,hw]
  rcases lt_trichotomy (rank i) (rank j) with ht | ht | ht
  · exact (Nat.ne_of_lt (mono ht hb) hkey).elim
  · rw [← h₁,← h₂,ht]
  · exact (Nat.ne_of_lt (mono ht ha) hkey.symm).elim

#print axioms separates

end ThreeProblems.FivePrefix
