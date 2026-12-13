import FCBulk.Transfer
import FCBulk.Lanes

/-! A whole packet of nonnegative transfers can be applied to a single
weighted row while retaining only its evaluation and coefficient bound. -/

namespace ThreeProblems.FCBulk

set_option linter.unusedSimpArgs false
set_option maxHeartbeats 900000

theorem lanes_to_int (N : Nat) (f : Nat → Nat) :
    (lanes N f : Int) = dot N (fun i => (f i : Int)) price := by
  simp [lanes,dot,price,Nat.shiftLeft_eq]

def total (N : Nat) (f : Nat → Nat) : Nat := ∑ i ∈ Finset.range N, f i

theorem total_bound (N : Nat) (f : Nat → Nat) (k : Nat) (h : ∀ i < N, f i ≤ k) :
    total N f ≤ N*k := by
  unfold total
  exact (Finset.sum_le_sum (s := Finset.range N) (g := fun _ => k)
    (fun i hi => h i (Finset.mem_range.mp hi))).trans_eq (by simp)

theorem total_dominates (N : Nat) (f : Nat → Nat) (i : Nat) (hi : i < N) :
    f i ≤ total N f :=
  Finset.single_le_sum (f := f) (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)

theorem total_residue (N : Nat) (f : Nat → Nat) :
    lanes N f % (2^40-1) = total N f % (2^40-1) := by
  change Nat.ModEq (2^40-1) (lanes N f) (total N f)
  have base : Nat.ModEq (2^40-1) (2^40) 1 := by decide
  induction N with
  | zero => rfl
  | succ k ih =>
    rw [lanes_succ, pow_mul, show total (k+1) f = f k + total k f by
      simp [total, Finset.sum_range_succ, Nat.add_comm]]
    exact ((by simpa using (base.pow k).mul_right (f k) :
      Nat.ModEq (2^40-1) ((2^40)^k * f k) (f k))).add ih

def delivered (N : Nat) (f dest : Nat → Nat) (i : Nat) : Nat :=
  ∑ a ∈ Finset.range N, if dest a = i then f a else 0

theorem delivered_le (N : Nat) (f dest : Nat → Nat) (i : Nat) :
    delivered N f dest i ≤ total N f := by
  apply Finset.sum_le_sum
  intro a _
  split <;> omega

theorem dot_delivered (N : Nat) (f dest : Nat → Nat) (x : Nat → Int)
    (h : ∀ a < N, dest a < N) :
    dot N (fun i => (delivered N f dest i : Int)) x =
      ∑ a ∈ Finset.range N, (f a : Int) * x (dest a) := by
  simp only [dot, delivered, Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero, Finset.sum_mul,
    ite_mul, zero_mul]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro a ha
  simp [h a (Finset.mem_range.mp ha)]

theorem lower_channel {N : Nat} {B : Nat → Bool} {row : Int} {st : Balance}
    {f g : Nat → Nat} {lim : Nat} (base : lower N B row st)
    (hf : ∀ i < N, f i ≤ lim) (hg : ∀ i < N, g i ≤ lim)
    (licensed : dot N (fun i => (f i : Int)) (bitValue B) ≤
      dot N (fun i => (g i : Int)) (bitValue B)) :
    lower N B row ⟨st.value + (lanes N f : Int) - (lanes N g : Int), st.bound + lim⟩ := by
  obtain ⟨c,hc,hv,hl⟩ := base
  let d := fun i => c i + (f i : Int) - (g i : Int)
  have hd (x : Nat → Int) : dot N d x = dot N c x + dot N (fun i => (f i : Int)) x -
      dot N (fun i => (g i : Int)) x := by
    simp only [d,dot,sub_mul,add_mul,Finset.sum_add_distrib,Finset.sum_sub_distrib]
  refine ⟨d, ?_, ?_, ?_⟩
  · intro i hi
    obtain ⟨c1,c2⟩ := abs_le.mp (hc i hi)
    have h1 := hf i hi
    have h2 := hg i hi
    change |c i + (f i : Int) - (g i : Int)| ≤ st.bound + (lim : Int)
    rw [abs_le]
    omega
  · rw [hd,hv]
    simp [lanes_to_int]
  · rw [hd]
    omega

def ordinaryMask (N width : Nat) (p : Nat → Bool) : Nat :=
  lanes N (fun i => if p i then 2^width-1 else 0)

theorem legal_support {N width R : Nat} {f : Nat → Nat} {p : Nat → Bool}
    (hw : width ≤ 40) (rep : lanes N f = R) (small : ∀ i < N, f i < 2^40)
    (ok : R &&& ordinaryMask N width p = R) :
    ∀ i < N, 0 < f i → p i = true := by
  intro i hi hp
  obtain ⟨b,hb⟩ := Nat.exists_testBit_of_ne_zero (Nat.ne_of_gt hp)
  have bit : b<40 := by
    by_contra e
    have hz := Nat.testBit_lt_two_pow ((small i hi).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega : 40≤b)))
    simp [hb] at hz
  have hm (j) (_ : j<N) : (if p j = true then 2^width-1 else 0 : Nat) < 2^40 := by
    split
    · exact (Nat.sub_lt (by positivity) (by decide)).trans_le (Nat.pow_le_pow_right (by decide) hw)
    · decide
  have h := congrArg (fun x : Nat => x.testBit (40*i+b)) ok
  cases flag : p i with
  | true => rfl
  | false =>
    simp only [← rep, ordinaryMask,Nat.testBit_and,lanes_bit N f small i b bit hi,
      lanes_bit N _ hm i b bit hi, flag, Bool.false_eq_true, ↓reduceIte,
      Nat.zero_testBit,hb] at h
    contradiction

def keyMask (width : Nat) (keys : List Nat) : Nat :=
  (keys.map fun i => (2^width-1) <<< (40*i)).sum

theorem keyMask_eq (width N : Nat) (keys : List Nat) (uniq : keys.Nodup)
    (small : ∀ i ∈ keys, i<N) :
    keyMask width keys = ordinaryMask N width (fun i => keys.contains i) := by
  induction keys with
  | nil => simp [keyMask,ordinaryMask,lanes]
  | cons a l ih =>
    have hnot := (List.nodup_cons.mp uniq).1
    have ha : a < N := small _ (by simp)
    have h := ih (List.nodup_cons.mp uniq).2 (fun i hi => small i (by simp [hi]))
    have e (i : Nat) :
        (if (a::l).contains i then 2^width-1 else 0) =
        (if i=a then 2^width-1 else 0) + (if l.contains i then 2^width-1 else 0) := by
      by_cases hia : i=a
      · subst i
        simp [hnot]
      · simp [hia,Ne.symm hia]
    change (2^width-1) <<< (40*a) + keyMask width l = _
    rw [h]
    unfold ordinaryMask lanes
    simp only [e,Nat.add_mul,Finset.sum_add_distrib,ite_mul,zero_mul,Finset.sum_ite_eq',
      Finset.mem_range,ha,ite_true,Nat.shiftLeft_eq]

theorem bit_nonneg (B : Nat → Bool) (i : Nat) : 0 ≤ bitValue B i := by
  cases e : B i <;> simp [bitValue,e]

theorem cut_upper (N : Nat) (f : Nat → Nat) (B : Nat → Bool) :
    dot N (fun i => (f i : Int)) (bitValue B) ≤ total N f := by
  rw [total,Nat.cast_sum]
  apply Finset.sum_le_sum
  intro i _
  cases e : B i <;> simp [bitValue,e]

theorem cut_all (N : Nat) (f : Nat → Nat) (B : Nat → Bool)
    (h : ∀ i < N, 0 < f i → B i = true) :
    dot N (fun i => (f i : Int)) (bitValue B) = total N f := by
  rw [total,Nat.cast_sum]
  apply Finset.sum_congr rfl
  intro i hi
  by_cases hf : 0 < f i
  · simp [bitValue,h _ (Finset.mem_range.mp hi) hf]
  · simp [Nat.eq_zero_of_not_pos hf]

theorem cut_none (N : Nat) (f : Nat → Nat) (B : Nat → Bool)
    (h : ∀ i < N, 0 < f i → B i = false) :
    dot N (fun i => (f i : Int)) (bitValue B) = 0 := by
  apply Finset.sum_eq_zero
  intro i hi
  by_cases hf : 0 < f i
  · simp [bitValue,h _ (Finset.mem_range.mp hi) hf]
  · simp [Nat.eq_zero_of_not_pos hf]

theorem cut_nonneg (N : Nat) (f : Nat → Nat) (B : Nat → Bool) :
    0 ≤ dot N (fun i => (f i : Int)) (bitValue B) := by
  apply Finset.sum_nonneg
  intro i _
  exact mul_nonneg (Int.natCast_nonneg _) (bit_nonneg B i)

end ThreeProblems.FCBulk
