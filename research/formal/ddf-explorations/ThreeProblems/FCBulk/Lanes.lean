import FCDual.Columns

/-! Exact operations on forty-bit lanes of a natural number. -/

namespace ThreeProblems.FCBulk

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

def lanes (N : Nat) (f : Nat → Nat) : Nat := ∑ i ∈ Finset.range N, f i * 2^(40*i)

theorem lanes_succ (N : Nat) (f : Nat → Nat) :
    lanes (N+1) f = 2^(40*N) * f N + lanes N f := by
  simp [lanes, Finset.sum_range_succ, Nat.add_comm, Nat.mul_comm]

theorem lanes_lt (N : Nat) (f : Nat → Nat) (hf : ∀ i < N, f i < 2^40) :
    lanes N f < 2^(40*N) := by
  induction N with
  | zero => simp [lanes]
  | succ N ih =>
    have lo := ih (fun i hi => hf i (by omega))
    have hi := hf N (by omega)
    rw [lanes_succ, Nat.mul_succ, pow_add]
    calc
      _ < 2^(40*N) * (f N + 1) := by rw [Nat.mul_succ]; omega
      _ ≤ _ := Nat.mul_le_mul_left _ hi

theorem lanes_bit (N : Nat) (f : Nat → Nat) (hf : ∀ i < N, f i < 2^40)
    (a b : Nat) (hb : b < 40) (ha : a < N) :
    (lanes N f).testBit (40*a+b) = (f a).testBit b := by
  induction N with
  | zero => omega
  | succ N ih =>
    have h := fun i (hi : i<N) => hf i (by omega)
    rw [lanes_succ, Nat.testBit_two_pow_mul_add _ (lanes_lt N f h)]
    by_cases u : a < N
    · rw [ite_eq_left (by omega), ih h u]
    · have e : a=N := by omega
      subst a
      rw [ite_eq_right (by omega)]
      simp

theorem lanes_select (N : Nat) (f : Nat → Nat) (p : Nat → Bool)
    (hf : ∀ i < N, f i < 2^40) :
    lanes N f &&& lanes N (fun i => if p i then 2^40-1 else 0) =
      lanes N (fun i => if p i then f i else 0) := by
  have hm (i) (_ : i<N) : (if p i = true then 2^40-1 else 0) < (2:Nat)^40 := by
    split <;> decide
  have hn (i) (hi : i<N) : (if p i = true then f i else 0) < 2^40 := by
    split
    · exact hf i hi
    · decide
  apply Nat.eq_of_testBit_eq
  intro k
  rw [Nat.testBit_and]
  by_cases high : 40*N ≤ k
  · have h1 := Nat.testBit_lt_two_pow (lanes_lt N f hf |>.trans_le (Nat.pow_le_pow_right (by decide) high))
    have h2 := Nat.testBit_lt_two_pow (lanes_lt N _ hn |>.trans_le (Nat.pow_le_pow_right (by decide) high))
    simp [h1,h2]
  · let a := k/40
    let b := k%40
    have ha : a<N := by dsimp [a]; omega
    have hb : b<40 := Nat.mod_lt _ (by decide)
    have ek : k=40*a+b := (Nat.div_add_mod k 40).symm
    rw [ek, lanes_bit N f hf a b hb ha, lanes_bit N _ hm a b hb ha, lanes_bit N _ hn a b hb ha]
    have ebit : (2^40-1 : Nat).testBit b = true := by
      rw [Nat.testBit_two_pow_sub_one]; simp [hb]
    cases e : p a <;> simp only [e, Bool.true_eq, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_testBit, Bool.and_false, Bool.and_true, ebit]

theorem lanes_exists (N R : Nat) (hR : R < 2^(40*N)) :
    ∃ f : Nat → Nat, (∀ i < N, f i < 2^40) ∧ lanes N f = R := by
  induction N generalizing R with
  | zero =>
    have : R=0 := by simpa using hR
    subst R
    exact ⟨fun _ => 0, by simp, by simp [lanes]⟩
  | succ N ih =>
    let q := 2^(40*N)
    have hp : 0 < q := by dsimp [q]; positivity
    obtain ⟨f,small,rep⟩ := ih (R%q) (Nat.mod_lt _ hp)
    let t := fun i => if i=N then R/q else f i
    have ht : R/q < 2^40 := by
      apply (Nat.div_lt_iff_lt_mul hp).mpr
      rw [Nat.mul_succ, pow_add] at hR
      simpa only [q,Nat.mul_comm (2^40) (2^(40*N))] using hR
    refine ⟨t, ?_, ?_⟩
    · intro i hi
      dsimp [t]
      split
      · exact ht
      · exact small i (by omega)
    · have en : lanes N t = lanes N f := by
        apply Finset.sum_congr rfl
        intro i hi
        simp [t, (Finset.mem_range.mp hi).ne]
      rw [lanes_succ, en, rep]
      simpa [t,q,Nat.add_comm] using Nat.mod_add_div R (2^(40*N))

def leastMask (width N : Nat) : Nat := lanes N (fun _ => 2^width-1)

theorem lanes_narrow (N R w : Nat) (hw : w ≤ 40)
    (hR : R < 2^(40*N)) (hm : R &&& leastMask w N = R) :
    ∃ f : Nat → Nat, (∀ i < N, f i < 2^w) ∧ lanes N f = R := by
  obtain ⟨f,small,rep⟩ := lanes_exists N R hR
  refine ⟨f, ?_, rep⟩
  intro i hi
  apply Nat.lt_of_not_ge
  intro bad
  have vf := small i hi
  have hn (j : Nat) (_ : j<N) : (2^w-1 : Nat) < 2^40 :=
    (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hw)
  obtain ⟨b,hb,bit⟩ := Nat.exists_ge_and_testBit_of_ge_two_pow bad
  have large : b<40 := by
    by_contra hr
    have := Nat.testBit_lt_two_pow (vf.trans_le (Nat.pow_le_pow_right (by decide) (by omega : 40≤b)))
    simp [bit] at this
  have hit := congrArg (fun s : Nat => s.testBit (40*i+b)) hm
  simp only [← rep, leastMask, Nat.testBit_and, lanes_bit N f small i b large hi,
    lanes_bit N _ hn i b large hi, bit, Bool.true_and, Nat.testBit_two_pow_sub_one] at hit
  simp [show ¬b<w by omega] at hit

end ThreeProblems.FCBulk
