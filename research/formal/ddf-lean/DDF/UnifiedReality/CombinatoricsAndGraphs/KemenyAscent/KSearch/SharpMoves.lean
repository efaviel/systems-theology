import DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.Kemeny

/-!
# Kemeny ascent on all canonical connected threshold codes

Add one candidate to the single-bit neighborhood. When the first one
has at least two preceding zeros, move it one place left, provided this
keeps the graph connected. The candidate is unique for that code.
Every terminal code for the resulting rule is globally optimal,
and every maximal improving walk reaches such an optimum.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.SharpMoves

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KContinuum
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch

def Canonical (n : ℕ) (c : List Bool) : Prop :=
  c.length = n ∧ ValidThresholdCode c ∧ c.head? = some false

def Single (n : ℕ) (c d : List Bool) : Prop :=
  ∃ i : ℕ, 1 ≤ i ∧ i + 1 < n ∧ d = flipBitAt c i

def FrontSwap (c d : List Bool) : Prop :=
  ∃ p rest, 2 ≤ p ∧ c = leadingZeroZeroCode p rest ∧ d = leadingZeroZeroEdit10 p rest

def Improves (n : ℕ) (c d : List Bool) : Prop :=
  Canonical n c ∧ Canonical n d ∧ value c < value d ∧ (Single n c d ∨ FrontSwap c d)

private theorem asCode {c : List Bool} (v : ValidThresholdCode c) : value c = kemenyCode c :=
  graphK_thresholdGraph_eq_kemenyCode c v

private theorem flipZero (pre tail : List Bool) :
    flipBitAt (pre ++ false :: tail) pre.length = pre ++ true :: tail := by
  unfold flipBitAt
  rw [List.take_left, List.getElem?_append_right (le_refl _), Nat.sub_self]
  simp [List.drop_append]

private theorem splitZeros (c : List Bool) (last : c.getLast? = some true) :
    ∃ p rest, c = leadingZeroZeroCode p rest := by
  induction c with
  | nil => simp at last
  | cons b t ih =>
    cases b with
    | true => exact ⟨0,t,rfl⟩
    | false =>
      have ht : t.getLast? = some true := by
        cases t with
        | nil => simp at last
        | cons a u => simpa using last
      obtain ⟨p,r,h⟩ := ih ht
      exact ⟨p+1,r,by rw [h,leadingZeroZeroCode,leadingZeroZeroCode,List.replicate_succ,List.cons_append]⟩

private theorem canonical_of_prefix {n : ℕ} {c : List Bool} (h : PrefixCode n c) :
    Canonical n c := by
  obtain ⟨len,v,t,rfl⟩ := h
  exact ⟨len,v,rfl⟩

private theorem advance {n p : ℕ} (hn : 4 ≤ n) (hp : 2 ≤ p) (t : List Bool)
    (hc : Canonical n (leadingZeroZeroCode p t)) :
    ∃ d, Improves n (leadingZeroZeroCode p t) d := by
  have len : p+1+t.length = n := by
    simpa [leadingZeroZeroCode,Nat.add_assoc,Nat.add_comm,Nat.add_left_comm] using hc.1
  by_cases empty : t = []
  · subst t
    simp only [List.length_nil, Nat.add_zero] at len
    have star : leadingZeroZeroCode p [] = List.replicate (n-1) false ++ [true] := by
      rw [leadingZeroZeroCode, show n-1=p by omega]
    have next : Canonical n (pineappleCode n 2) :=
      ⟨by simp [pineappleCode]; omega, ⟨by simp [pineappleCode], by
        rw [pineappleCode, List.getLast?_append_of_ne_nil _ (by simp)]
        rfl⟩, by simp [pineappleCode]⟩
    refine ⟨_, hc, next, ?_, Or.inl ⟨1,by decide,by omega,?_⟩⟩
    · rw [asCode hc.2.1, asCode next.2.1, star]
      obtain ⟨gap,pos⟩ := kemenyCode_pineapple2_sub_star_exact n hn
      exact sub_pos.mp (gap.symm ▸ pos)
    · have h := flipZero [false] (List.replicate (n-3) false ++ [true])
      rw [star, show n-1 = n-3+1+1 by omega, List.replicate_succ, List.replicate_succ]
      simpa [pineappleCode,show n-1-2=n-3 by omega] using h.symm
  have last : t.getLast? = some true := by
    have h := hc.2.1.2
    rw [leadingZeroZeroCode, List.getLast?_append_of_ne_nil _ (by simp)] at h
    cases t with
    | nil => contradiction
    | cons b s => simpa using h
  have count := Nat.succ_le_of_lt (List.count_pos_iff.mpr (List.mem_of_getLast? last))
  have side (b : Bool) :
      Canonical n (List.replicate (p-1) false ++ true :: b :: t) := by
    have l : (List.replicate (p-1) false ++ true :: b :: t).length = n := by
      simp
      omega
    refine ⟨l,⟨by omega,?_⟩,?_⟩
    · rw [List.getLast?_append_of_ne_nil _ (by simp), List.getLast?_cons, List.getLast?_cons, last]
      rfl
    · rw [show p-1=p-2+1 by omega, List.replicate_succ]
      rfl
  obtain ⟨_,_,choice⟩ := leading_zero_zero_Q_cancelling_combo_pos p hp t count
  rcases choice with a | b
  · refine ⟨leadingZeroZeroEdit10 p t, hc, side false, ?_, Or.inr ⟨p,t,hp,rfl,rfl⟩⟩
    rwa [asCode hc.2.1, asCode (c := leadingZeroZeroEdit10 p t) (side false).2.1]
  · refine ⟨leadingZeroZeroEdit11 p t, hc, side true, ?_, Or.inl ⟨p-1,by omega,?_,?_⟩⟩
    · rwa [asCode hc.2.1, asCode (c := leadingZeroZeroEdit11 p t) (side true).2.1]
    · have := List.length_pos_iff.mpr empty
      omega
    · have h := flipZero (List.replicate (p-1) false) (true :: t)
      rw [List.length_replicate] at h
      have eq : List.replicate p false = List.replicate (p-1) false ++ [false] := by
        rw [← List.replicate_succ', show p-1+1=p by omega]
      rw [leadingZeroZeroCode, eq, List.append_assoc]
      exact h.symm

/-- Every terminal word is optimal among all connected codes of this order. -/
theorem terminal_iff_global {n : ℕ} (hn : 4 ≤ n) {c : List Bool} (hc : Canonical n c) :
    (¬ ∃ d, Improves n c d) ↔ GlobalBest n c := by
  constructor
  · intro stop
    obtain ⟨p,t,rfl⟩ := splitZeros c hc.2.1.2
    match p with
    | 0 => exact absurd hc.2.2 (by simp [leadingZeroZeroCode])
    | 1 =>
      have pref : PrefixCode n (leadingZeroZeroCode 1 t) := ⟨hc.1,hc.2.1,t,rfl⟩
      apply (all_orders_terminal_iff_global n hn _ pref).mp
      rintro ⟨d,_,hd,lt,i,lo,hi,eq⟩
      exact stop ⟨d,hc,canonical_of_prefix hd,lt,Or.inl ⟨i,by omega,hi,eq⟩⟩
    | p+2 => exact False.elim (stop (advance hn (by omega) t hc))
  · rintro best ⟨d,_,hd,gain,_⟩
    exact (best d hd.1 hd.2.1).not_gt gain

private theorem firstOne (p : ℕ) (t : List Bool) :
    (leadingZeroZeroCode p t).idxOf true = p := by
  unfold leadingZeroZeroCode
  induction p with
  | zero => rfl
  | succ p ih =>
    rw [List.replicate_succ, List.cons_append, List.idxOf_cons_ne _ (by decide), ih]

theorem unique_swap {c d e : List Bool} (a : FrontSwap c d) (b : FrontSwap c e) : d = e := by
  obtain ⟨p,t,_,rfl,rfl⟩ := a
  obtain ⟨q,u,_,eq,rfl⟩ := b
  have same := congrArg (List.idxOf true) eq
  rw [firstOne,firstOne] at same
  subst q
  simp only [leadingZeroZeroCode,List.append_cancel_left_eq,List.cons.injEq,true_and] at eq
  rw [eq]

/-- At every suboptimal single-flip trap, the one allowed swap must strictly improve. -/
theorem escape {n : ℕ} (hn : 4 ≤ n) {c : List Bool} (hc : Canonical n c)
    (bad : ¬GlobalBest n c) (stuck : ∀ d, Single n c d → value d ≤ value c) :
    ∃! d, FrontSwap c d ∧ Canonical n d ∧ value c < value d := by
  obtain ⟨d,_,hd,gain,step⟩ := not_not.mp (mt (terminal_iff_global hn hc).mp bad)
  have swap := step.resolve_left (fun s => (stuck d s).not_gt gain)
  exact ⟨d,⟨swap,hd,gain⟩,fun _ e => unique_swap e.1 swap⟩

/-- Arbitrary strict choices terminate. Each step removes at least one
word from the finite set of codes whose score is higher. -/
theorem improving_wf (n : ℕ) : WellFounded (fun d c => Improves n c d) := by
  let higher := fun c => Finset.univ.filter (fun f : Fin n → Bool => value c < value (List.ofFn f))
  refine Subrelation.wf ?_
    (measure (fun c => (higher c).card)).wf
  rintro d c ⟨_,⟨len,_,_⟩,lt,_⟩
  subst n
  apply Finset.card_lt_card
  constructor
  · intro f hf
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, lt.trans (Finset.mem_filter.mp hf).2⟩
  · intro sub
    have mem : d.get ∈ higher c := Finset.mem_filter.mpr
      ⟨Finset.mem_univ _, by simpa only [List.ofFn_get] using lt⟩
    have h := (Finset.mem_filter.mp (sub mem)).2
    rw [List.ofFn_get] at h
    exact lt_irrefl _ h

theorem optimal_path {n : ℕ} (hn : 4 ≤ n) (c : List Bool) (hc : Canonical n c) :
    ∃ d, Relation.ReflTransGen (Improves n) c d ∧ GlobalBest n d := by
  induction c using (improving_wf n).induction with
  | h c ih =>
    by_cases step : ∃ d, Improves n c d
    · obtain ⟨d,hd⟩ := step
      obtain ⟨e,path,best⟩ := ih d hd hd.2.1
      exact ⟨e,.head hd path,best⟩
    · exact ⟨c,.refl,(terminal_iff_global hn hc).mp step⟩

private theorem trap_scores :
    kemenyCode [false,false,true,false,true] = 85/24 ∧
    kemenyCode [false,true,true,false,true] = 7/2 ∧
    kemenyCode [false,false,false,false,true] = 7/2 ∧
    kemenyCode [false,false,true,true,true] = 49/15 ∧
    kemenyCode [false,true,false,false,true] = 11/3 := by decide +kernel

/-- At order five every single flip loses, but the extra swap gains 1/8. -/
theorem sharp_five :
    let c := [false,false,true,false,true]
    let d := [false,true,false,false,true]
    Canonical 5 c ∧ (∀ e, Single 5 c e → value e < value c) ∧
      Improves 5 c d ∧ value d - value c = 1/8 ∧ ¬GlobalBest 5 c := by
  intro c d
  have hc : Canonical 5 c := ⟨rfl,⟨by decide,rfl⟩,rfl⟩
  have hd : Canonical 5 d := ⟨rfl,⟨by decide,rfl⟩,rfl⟩
  obtain ⟨a,b,f,g,h⟩ := trap_scores
  have vc : value c = 85/24 := (asCode hc.2.1).trans a
  have vd : value d = 11/3 := (asCode hd.2.1).trans h
  have gain : value c < value d := by rw [vc,vd]; norm_num
  refine ⟨hc,?_,⟨hc,hd,gain,Or.inr ⟨2,[false,true],by decide,rfl,rfl⟩⟩,?_,?_⟩
  · rintro e ⟨i,lo,hi,rfl⟩
    have cases : i=1 ∨ i=2 ∨ i=3 := by omega
    rw [vc]
    rcases cases with rfl | rfl | rfl
    · change value [false,true,true,false,true] < _
      rw [asCode (c := [false,true,true,false,true]) ⟨by decide,rfl⟩,b]
      norm_num
    · change value [false,false,false,false,true] < _
      rw [asCode (c := [false,false,false,false,true]) ⟨by decide,rfl⟩,f]
      norm_num
    · change value [false,false,true,true,true] < _
      rw [asCode (c := [false,false,true,true,true]) ⟨by decide,rfl⟩,g]
      norm_num
  · rw [vc,vd]
    norm_num
  · exact fun best => (best d hd.1 hd.2.1).not_gt gain

/-! The exact equality case of the two-candidate selector. -/
namespace Equality

open DDF.UnifiedReality.CombinatoricsAndGraphs.ThresholdKemenyFourRunElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyTheorem38AndAllRunsElimination
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyConjecture313CompleteProof

def P (k d : ℚ) := (k^2 + d) * ((k+2)*d - 5*k + 4) - 2*k*(k-1)*(k-2)

theorem gap {k d t : ℚ} (hk : 3 ≤ k) (ht : 0 < t) (hd : 2*t = k^2+d) :
    pineappleK t k - pineappleK t (k-1) =
    (k-1)*P k d / (k*(k+1)*(2*t+(k-1)*(k-2))*(2*t+k*(k-1))) := by
  have h0 : 0 < k := by linarith
  have h1 : 0 < k-1 := by linarith
  have h2 : 0 < k-2 := by linarith
  have h3 : 0 < 2*t+(k-1)*(k-2) := by positivity
  have h4 : 0 < 2*t+k*(k-1) := by positivity
  rw [show d = 2*t-k^2 by linarith]
  unfold pineappleK P
  rw [show k-1+1=k by ring, show k-1-1=k-2 by ring]
  field_simp
  ring

theorem increasing {k : ℚ} (hk : 3 ≤ k) {d e : ℚ} (hd : 0 ≤ d) (h : d ≤ e) :
    P k d ≤ P k e := by
  have h1 : 0 ≤ (k+2)*(k^2+d+e)-5*k+4 := by
    have h2 : 9 ≤ k^2 := by nlinarith
    nlinarith [mul_nonneg (show 0 ≤ k+2 by linarith) (show 0 ≤ k^2+d+e-9 by linarith)]
  unfold P
  linarith only [mul_nonneg (sub_nonneg.mpr h) h1]

theorem large_remainder {k d : ℚ} (hk : 3 ≤ k) (hd : 7 ≤ d) : 0 < P k d := by
  apply lt_of_lt_of_le _ (increasing hk (by norm_num : (0:ℚ) ≤ 7) hd)
  rw [show P k 7 = 24*k^2+10*k+126 by unfold P; ring]
  positivity

theorem small_remainder {k d : ℚ} (hk : 23 ≤ k) (hd : 0 ≤ d) (h : d ≤ 6) :
    P k d < 0 := by
  apply lt_of_le_of_lt (increasing (by linarith : 3 ≤ k) hd h)
  set x := k-23
  have hx : 0 ≤ x := by unfold x; linarith
  rw [show P k 6 = -(x^3+47*x^2+573*x+387) by unfold P x; ring]
  exact neg_neg_of_pos (by positivity)

private theorem finite_check :
    ∀ k : Fin 23, ∀ d : Fin 7, 3 ≤ k.val →
      ((k.val : ℤ)^2+d.val)*(((k.val:ℤ)+2)*d.val-5*k.val+4)
        - 2*k.val*((k.val:ℤ)-1)*((k.val:ℤ)-2) = 0 →
      k.val = 6 ∧ d.val = 4 := by decide +kernel

theorem only_zero (k d : ℕ) (hk : 3 ≤ k) (h : P k d = 0) : k = 6 ∧ d = 4 := by
  have hd : d < 7 := by
    by_contra! bad
    exact (large_remainder (k := k) (d := d) (by exact_mod_cast hk)
      (by exact_mod_cast bad)).ne' h
  have hb : k < 23 := by
    by_contra! bad
    exact (small_remainder (k := k) (d := d) (by exact_mod_cast bad) (by positivity)
      (by exact_mod_cast (show d ≤ 6 by omega))).ne h
  apply finite_check ⟨k,hb⟩ ⟨d,hd⟩ hk
  unfold P at h
  dsimp only
  exact_mod_cast h

theorem tie_only_at_21 (n : ℕ) (hn : 4 ≤ n) :
    let t := n-1
    let k := Nat.sqrt (2*t)
    3 ≤ k → pineappleK t ((k-1 : ℕ) : ℚ) = pineappleK t k → n = 21 := by
  intro t k hk eq
  let d := 2*t - k*k
  have he : 2*t = k^2+d := by
    have h : k*k ≤ 2*t := Nat.sqrt_le _
    unfold d
    rw [sq]
    omega
  have h0 : (3:ℚ) ≤ k := by exact_mod_cast hk
  have ht : (0:ℚ) < t := by exact_mod_cast (show 0 < t by unfold t; omega)
  have h1 : 0 < (k:ℚ)-1 := by linarith
  have h2 : 0 < (k:ℚ)-2 := by linarith
  rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one] at eq
  have g := gap (d := d) h0 ht (by exact_mod_cast he)
  rw [← eq, sub_self] at g
  have zero : P k d = 0 := by
    have pos : 0 < (k:ℚ)*(k+1)*(2*t+(k-1)*(k-2))*(2*t+k*(k-1)) := by positivity
    have prod := (div_eq_zero_iff.mp g.symm).resolve_right pos.ne'
    exact (mul_eq_zero.mp prod).resolve_left h1.ne'
  obtain ⟨r,s⟩ := only_zero k d hk zero
  rw [r,s] at he
  unfold t at he
  norm_num at he
  omega

theorem unique_off_21 (n : ℕ) (hn : 4 ≤ n) (hne : n ≠ 21)
    (c : List Bool) (len : c.length = n) (valid : ValidThresholdCode c)
    (best : graphK (thresholdGraph (pineappleCode n (optimalPineappleR n))) ≤
      graphK (thresholdGraph c)) :
    false :: c.tail = pineappleCode n (optimalPineappleR n) ∧
    Nonempty (thresholdGraph c ≃g thresholdGraph (pineappleCode n (optimalPineappleR n))) := by
  obtain ⟨_,_,_,_,_,_,unique⟩ := breen_conjecture_3_13_exact_optimal_pineapple_selector n hn
  apply unique _ c len valid best
  let k := Nat.sqrt (2*(n-1))
  have b : 2 ≤ k := by
    have h : 2*(n-1) < (k+1)*(k+1) := Nat.lt_succ_sqrt _
    by_contra! bad
    have hle : k+1 ≤ 2 := by omega
    have := Nat.mul_le_mul hle hle
    omega
  by_cases h : k = 2
  · exact Or.inl h
  exact Or.inr (fun eq => hne (tie_only_at_21 n hn (by change 3 ≤ k; omega) eq))

/-- In the range of the sharp rounding formula the integer sign test
reduces to a square root. At order 246 this formula still fails. -/
theorem rounding (n : ℕ) (hn : 247 ≤ n) :
    optimalPineappleR n = Nat.sqrt (2*n-9) := by
  let t := n-1
  let k := Nat.sqrt (2*t)
  let d := 2*t - k*k
  have hl : k*k ≤ 2*t := Nat.sqrt_le _
  have hu : 2*t < (k+1)*(k+1) := Nat.lt_succ_sqrt _
  have he : 2*t = k^2+d := by unfold d; rw [sq]; omega
  have tt : 492 ≤ 2*t := by unfold t; omega
  have hk : 22 ≤ k := by
    by_contra! bad
    have m := Nat.mul_le_mul (show k+1 ≤ 22 by omega) (show k+1 ≤ 22 by omega)
    omega
  have h0 : (3:ℚ) ≤ k := by exact_mod_cast (show 3 ≤ k by omega)
  have ht : (0:ℚ) < t := by exact_mod_cast (show 0 < t by omega)
  have h1 : 0 < (k:ℚ)-1 := by linarith
  have h2 : 0 < (k:ℚ)-2 := by linarith
  have pos : 0 < (k:ℚ)*(k+1)*(2*t+(k-1)*(k-2))*(2*t+k*(k-1)) := by positivity
  have g := gap (d := d) h0 ht (by exact_mod_cast he)
  have sub : ((k-1 : ℕ) : ℚ) = (k:ℚ)-1 := by
    rw [Nat.cast_sub (show 1 ≤ k by omega), Nat.cast_one]
  have eq : 2*n-9 + 7 = 2*t := by unfold t; omega
  change (if 2 ≤ k - 1 ∧ pineappleK t ((k-1 : ℕ) : ℚ) > pineappleK t k
    then k-1 else k) = _
  rw [sub]
  by_cases h : d ≤ 6
  · have h23 : 23 ≤ k := by
      by_contra! bad
      have m := Nat.mul_le_mul (show k ≤ 22 by omega) (show k ≤ 22 by omega)
      rw [sq] at he
      omega
    have neg := small_remainder (k := k) (d := d) (by exact_mod_cast h23)
      (by positivity) (by exact_mod_cast h)
    have win : pineappleK t k < pineappleK t ((k:ℚ)-1) := by
      apply sub_neg.mp
      rw [g]
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg h1 neg) pos
    rw [ite_eq_left ⟨by omega, win⟩]
    apply Nat.eq_sqrt.mpr
    have hh : (k-1)*(k-1)+2*k = k*k+1 := by
      obtain ⟨x,hx⟩ := Nat.exists_eq_add_of_le (show 1 ≤ k by omega)
      rw [hx, Nat.add_sub_cancel_left]
      ring
    rw [show k-1+1=k by omega]
    rw [sq] at he
    omega
  · have gp := large_remainder (k := k) (d := d) h0
      (by exact_mod_cast (show 7 ≤ d by omega))
    have win : pineappleK t ((k:ℚ)-1) < pineappleK t k := by
      apply sub_pos.mp
      rw [g]
      exact div_pos (mul_pos h1 gp) pos
    rw [ite_eq_right (fun bad => win.asymm bad.2)]
    apply Nat.eq_sqrt.mpr
    rw [sq] at he
    omega

theorem rounding_sharp : optimalPineappleR 246 ≠ Nat.sqrt (2*246-9) := by
  decide +kernel

end Equality

end DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyAscent.KSearch.SharpMoves
