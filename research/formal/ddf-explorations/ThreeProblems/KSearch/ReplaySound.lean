import KSearch.Replay

/-! # Correctness of the integer comparison and the finite traversal -/

namespace ThreeProblems.KSearch.Replay

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open ThreeProblems.KLocal

set_option maxHeartbeats 2000000
set_option maxRecDepth 8192

private theorem step_frac (p k s S : ℕ) (hk : 2 ≤ k) (v : ℤ) (w : ℕ) (hw : 0 < w) :
    let g := k*(k-1)
    let den := g*(p+k)
    let d : ℤ := 2*(s : ℤ) - (2*p*k+g : ℕ)
    let z := 2*d*(2*(S : ℤ)-d)-(4*S*g : ℕ)
    let D : ℚ := s - (k : ℚ)*p - (k : ℚ)*(k-1 : ℚ)/2
    ((z*w+v*den : ℤ) : ℚ) / (den*w : ℕ) =
      4*((2*D*(S-D)/((k : ℚ)*(k-1 : ℚ))-S)/(p+(k : ℚ))) + v/(w : ℚ) := by
  have hkn : 1 ≤ k := by omega
  have hp : 0 < (k : ℚ) := by exact_mod_cast (show 0 < k by omega)
  have hk1 : 0 < (k : ℚ)-1 := sub_pos.mpr (by exact_mod_cast (show 1 < k by omega))
  have hw' : 0 < (w : ℚ) := by exact_mod_cast hw
  dsimp only
  push_cast [Nat.cast_sub hkn]
  field_simp
  ring

theorem parts_value (S : ℕ) (ps : List ℕ) :
    let u := parts S ps ps.length ps.sum
    0 < u.2 ∧ (u.1 : ℚ)/u.2 = 4*wholeCodeTeleSum S ps := by
  induction ps with
  | nil => simp [parts, wholeCodeTeleSum]
  | cons p ps ih =>
    cases ps with
    | nil => simp [parts, wholeCodeTeleSum]
    | cons t ts =>
      let rest := t :: ts
      let k := rest.length+1
      let v := parts S rest rest.length rest.sum
      have hk : 2 ≤ k := by simp [k,rest]
      have hp : 0 < k*(k-1)*(p+k) := by
        exact Nat.mul_pos (Nat.mul_pos (by omega) (by omega)) (by omega)
      change 0 < v.2 ∧ (v.1 : ℚ)/v.2 = 4*wholeCodeTeleSum S rest at ih
      simp only [List.length_cons, List.sum_cons, parts, Nat.add_sub_cancel, Nat.add_sub_cancel_left]
      refine ⟨Nat.mul_pos hp ih.1, ?_⟩
      have hv := step_frac p k (p+rest.sum) S hk v.1 v.2 ih.1
      dsimp only at hv
      rw [ih.2] at hv
      simp only [v,k,rest,List.length_cons,List.sum_cons,Nat.add_sub_cancel] at hv
      rw [hv]
      rw [show wholeCodeTeleSum S (p::t::ts) = _ + wholeCodeTeleSum S (t::ts) from rfl,
        mul_add]
      simp only [List.sum_cons, List.length_cons]

theorem score_value (c : List Bool) (hv : ValidThresholdCode c) :
    let ps := onePositionsFrom 1 c.tail
    let z := score ps
    0 < z.2 ∧ (z.1 : ℚ)/z.2 =
      4*(graphK (thresholdGraph c) - ((c.length-1 : ℕ) : ℚ) + 1/2) := by
  let ps := onePositionsFrom 1 c.tail
  let S := ps.sum
  let k := ps.length
  let u := parts S ps k S
  have h := whole_code_telescoping_identity c hv
  rw [← graphK_thresholdGraph_eq_kemenyCode c hv] at h
  change 0 < (S : ℚ) ∧ _ ∧ (S : ℚ)*(graphK (thresholdGraph c)-_) =
    -(S : ℚ)/2 + (k : ℚ)*(k-1 : ℚ)/4 + wholeCodeTeleSum S ps at h
  have hs : 0 < S := by exact_mod_cast h.1
  have hk : 1 ≤ k := by
    apply Nat.one_le_iff_ne_zero.mpr
    intro he
    have hem := List.length_eq_zero_iff.mp he
    change 0 < ps.sum at hs
    simp [hem] at hs
  have hpart := parts_value S ps
  change 0 < u.2 ∧ (u.1 : ℚ)/u.2 = _ at hpart
  have hu : 0 < (u.2 : ℚ) := by exact_mod_cast hpart.1
  have hpe := (div_eq_iff hu.ne').mp hpart.2
  refine ⟨Nat.mul_pos hpart.1 hs, ?_⟩
  change ((u.1 + (k*(k-1)*u.2 : ℕ) : ℤ) : ℚ) / (u.2*S : ℕ) = _
  push_cast [Nat.cast_sub hk]
  apply (div_eq_iff (mul_pos hu h.1).ne').mpr
  linear_combination hpe - 4*(u.2 : ℚ)*h.2.2

theorem improves_of_beats (c d : List Bool) (hc : ValidThresholdCode c)
    (hd : ValidThresholdCode d) (hl : d.length = c.length)
    (hb : beats (score (onePositionsFrom 1 c.tail)) (score (onePositionsFrom 1 d.tail)) = true) :
    graphK (thresholdGraph c) < graphK (thresholdGraph d) := by
  obtain ⟨hc0,hec⟩ := score_value c hc
  obtain ⟨hd0,hed⟩ := score_value d hd
  rw [show d.length - 1 = c.length - 1 by omega] at hed
  rw [beats, decide_eq_true_eq] at hb
  have hc' : (0 : ℚ) < (score (onePositionsFrom 1 c.tail)).2 := by exact_mod_cast hc0
  have hd' : (0 : ℚ) < (score (onePositionsFrom 1 d.tail)).2 := by exact_mod_cast hd0
  have hh : ((score (onePositionsFrom 1 c.tail)).1 : ℚ)/(score (onePositionsFrom 1 c.tail)).2 <
      ((score (onePositionsFrom 1 d.tail)).1 : ℚ)/(score (onePositionsFrom 1 d.tail)).2 :=
    (div_lt_div_iff₀ hc' hd').mpr (by exact_mod_cast hb)
  rw [hec,hed] at hh
  linarith

private theorem positions_append (p : ℕ) (xs ys : List Bool) :
    onePositionsFrom p (xs ++ ys) =
      onePositionsFrom p xs ++ onePositionsFrom (p + xs.length) ys := by
  induction xs generalizing p with
  | nil => simp [onePositionsFrom]
  | cons b xs ih =>
    cases b <;> simp [onePositionsFrom, ih,
      show p+1+xs.length = p+(xs.length+1) by omega]

private theorem positions_lt (p j : ℕ) (xs : List Bool) (h : j ∈ onePositionsFrom p xs) :
    j < p + xs.length := by
  induction xs generalizing p with
  | nil => simp [onePositionsFrom] at h
  | cons b xs ih =>
    cases b
    · simp [onePositionsFrom] at h
      have hh := ih (p+1) h
      simp; omega
    · simp [onePositionsFrom] at h
      rcases h with he | h
      · simp; omega
      · have hh := ih (p+1) h
        simp; omega

private theorem split_position (p j : ℕ) (xs : List Bool) (h : j ∈ onePositionsFrom p xs) :
    ∃ u v, xs = u ++ true :: v ∧ j = p + u.length := by
  induction xs generalizing p with
  | nil => simp [onePositionsFrom] at h
  | cons b xs ih =>
    by_cases hc : b = true ∧ j = p
    · exact ⟨[],xs,by simp [hc.1],by simp [hc.2]⟩
    have ht : j ∈ onePositionsFrom (p+1) xs := by
      cases b
      · simpa [onePositionsFrom] using h
      · simp [onePositionsFrom] at h
        exact h.resolve_left (by simpa using hc)
    obtain ⟨u,v,rfl,hj⟩ := ih (p+1) ht
    exact ⟨b::u,v,rfl,by simp; omega⟩

private theorem gap_positions (a : ℕ) (tail : List Bool) :
    onePositionsFrom 1 (gapCode a tail).tail =
      List.range' 1 a ++ onePositionsFrom (a+2) tail := by
  rw [gapCode, List.tail_cons, prefix_positions]
  simp [onePositionsFrom, Nat.add_comm 1 a, Nat.add_assoc]

theorem leaf_sound (a : ℕ) (tail : List Bool) (ha : 1 ≤ a) (hl : tail.getLast? = some true)
    (h : leaf a (onePositionsFrom (a+2) tail) = true) :
    HasPreservingAscent (gapCode a tail) := by
  have hv : ValidThresholdCode (gapCode a tail) := by
    apply valid_prefix (List.replicate a true)
    have ht : tail ≠ [] := by rintro rfl; simp at hl
    rwa [List.getLast?_cons_of_ne_nil ht]
  have ht : 1 ≤ tail.length := by
    have hn : tail ≠ [] := by rintro rfl; simp at hl
    exact List.length_pos_iff.mpr hn
  have make (i : ℕ) (hi : 2 ≤ i) (hj : i+1 < (gapCode a tail).length)
      (hb : beats (score (List.range' 1 a ++ onePositionsFrom (a+2) tail))
        (score (onePositionsFrom 1 (flipBitAt (gapCode a tail) i).tail)) = true) :
      HasPreservingAscent (gapCode a tail) := by
    obtain ⟨hle,hval⟩ := legal _ hv i hj
    exact ⟨i,hi,hj,improves_of_beats _ _ hv hval hle (by rwa [gap_positions])⟩
  rw [leaf, Bool.or_eq_true] at h
  rcases h with h | h
  · apply make (a+1) (by omega)
    · simp [gapCode]; omega
    have hf : flipBitAt (gapCode a tail) (a+1) =
        false :: (List.replicate a true ++ true :: tail) := by
      simpa [gapCode] using flip_split (false :: List.replicate a true) tail false
    rw [hf, List.tail_cons, prefix_positions]
    simpa [onePositionsFrom, Nat.add_comm 1 a, Nat.add_assoc] using h
  obtain ⟨j,hj,hb⟩ := List.any_eq_true.mp h
  have hmem := List.mem_of_mem_dropLast hj
  obtain ⟨u,v,rfl,rfl⟩ := split_position (a+2) j tail hmem
  have hu : a+2+u.length ∉ onePositionsFrom (a+2) u := by
    intro hm
    exact (lt_irrefl _) (positions_lt _ _ _ hm)
  have hn : v ≠ [] := by
    rintro rfl
    rw [positions_append] at hj
    simp [onePositionsFrom, hu] at hj
  have hvlen := List.length_pos_iff.mpr hn
  apply make (a+2+u.length) (by omega)
  · simp [gapCode]; omega
  have hf : flipBitAt (gapCode a (u ++ true :: v)) (a+2+u.length) =
      gapCode a (u ++ false :: v) := by
    have hi := flip_split (false :: (List.replicate a true ++ false :: u)) v true
    simpa [gapCode, List.append_assoc, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using hi
  rw [hf, gap_positions, positions_append]
  rw [positions_append] at hb
  simp only [onePositionsFrom, ↓reduceIte] at hb
  rw [List.erase_append_right _ hu, List.erase_cons_head] at hb
  simpa [positions_append, onePositionsFrom] using hb

/-- Each preceding zero shifts every remaining one to its right. -/
def extra : List Bool → ℕ
  | [] => 0
  | true :: t => extra t
  | false :: t => t.count true + extra t

theorem mass_extra (p : ℕ) (bs : List Bool) :
    ((onePositionsFrom p bs).sum : ℚ) =
      (bs.count true : ℚ) * p + (bs.count true : ℚ) * (bs.count true - (1 : ℚ))/2 + extra bs := by
  induction bs generalizing p with
  | nil => simp [extra,onePositionsFrom]
  | cons b bs ih =>
    cases b <;> simp [extra,onePositionsFrom,ih] <;> ring

theorem fill_sound (a : ℕ) (bs : List Bool) (p b fuel : ℕ) (rev : List ℕ)
    (hf : b + bs.count true ≤ fuel) (hb : extra bs ≤ b)
    (h : fill a fuel (bs.count true) p b rev = true) :
    leaf a (rev.reverse ++ onePositionsFrom p bs) = true := by
  induction bs generalizing p b fuel rev with
  | nil =>
    cases fuel <;> simpa [fill,onePositionsFrom] using h
  | cons bit bs ih =>
    by_cases hz : (bit :: bs).count true = 0
    · have hn : onePositionsFrom p (bit::bs) = [] := by
        apply List.length_eq_zero_iff.mp
        rw [count_positions,hz]
      rw [hn,List.append_nil]
      cases fuel <;> simpa [fill,hz] using h
    cases fuel with
    | zero => omega
    | succ n =>
      rw [fill, ite_eq_right hz, Bool.and_eq_true] at h
      cases bit
      · simp only [extra, List.count_cons_of_ne (by decide : false ≠ true)] at hb hf h hz
        have hh := h.2
        rw [Bool.or_eq_true] at hh
        have hstep : fill a n (bs.count true) (p+1) (b-bs.count true) rev = true := by
          rcases hh with left | right
          · have hl := of_decide_eq_true left
            omega
          · exact right
        apply ih (p+1) (b-bs.count true) n rev (by omega) (by omega) hstep
      · simp at hf h
        have htail := ih (p+1) b n (p::rev) (by omega) hb h.1
        simpa [onePositionsFrom,List.append_assoc] using htail

theorem row_sound (a : ℕ) (tail : List Bool) (ha : 1 ≤ a) (hl : tail.getLast? = some true)
    (R : ℕ) (he : R = a+tail.count true) (h5 : 5 ≤ R) (h9 : R ≤ 9)
    (high2 : ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) < (R : ℚ)*(R+2 : ℚ))
    (high1 : 8 ≤ R →
      ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) < (R : ℚ)*(R+1 : ℚ))
    (rowOk : row R a = true) : HasPreservingAscent (gapCode a tail) := by
  let q := tail.count true
  let shift := extra tail
  have hvol : ((onePositionsFrom 1 (gapCode a tail).tail).sum : ℚ) =
      tri R + q + shift := by
    rw [gap_positions,List.sum_append,Nat.cast_add,consecutive_sum,mass_extra,he]
    dsimp only [q,shift,tri]
    push_cast
    ring
  have htri : ((R*(R+1)/2 : ℕ) : ℚ) = tri R := by
    interval_cases R <;> norm_num [tri]
  have hcap : q+shift ≤ budget R := by
    rw [hvol,← htri] at high2 high1
    unfold budget
    split
    · rename_i h8
      have hNat : R*(R+1)/2 + q + shift < R*(R+1) := by exact_mod_cast high1 h8
      omega
    · have hNat : R*(R+1)/2 + q + shift < R*(R+2) := by exact_mod_cast high2
      omega
  rw [row, show R-a = q by omega, Bool.or_eq_true] at rowOk
  apply leaf_sound a tail ha hl
  have h := fill_sound a tail (a+2) (budget R-q) (budget R-q+q) []
    (by dsimp only [q]; omega) (by change shift ≤ budget R-q; omega)
  simp only [List.reverse_nil,List.nil_append] at h
  apply h
  rcases rowOk with hi | hi
  · have := of_decide_eq_true hi
    omega
  · exact hi

end ThreeProblems.KSearch.Replay
