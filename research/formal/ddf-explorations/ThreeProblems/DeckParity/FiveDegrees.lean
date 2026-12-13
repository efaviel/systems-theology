import DeckFour.FiveOp
import DeckGraphs.EdgeMoments

/-!
# Bounded degree keys for the five-deck census

Each predecessor mask is spread into sixteen-bit digits. Adding the masks
computes all future degrees simultaneously. The same radix stores past
degrees and endpoint weights without carries for at most eleven events.
-/

namespace DeckParity.FiveDegrees

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

set_option maxHeartbeats 4000000
set_option maxRecDepth 32768

/-- Add the bottom and top to a triangular relation code. -/
abbrev relBound (m a : ℕ) := addBoundsRel (FiveCover.triRel m a)

private def total : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => total n f + f n

private theorem total_fin (n : ℕ) (f : ℕ → ℕ) :
    total n f = ∑ i : Fin n, f i.val := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total, ih, Fin.sum_univ_castSucc]; rfl

private theorem total_congr {n : ℕ} {f g : ℕ → ℕ} (h : ∀ i < n, f i = g i) :
    total n f = total n g := by
  rw [total_fin, total_fin]
  exact Finset.sum_congr rfl fun i _ => h i i.isLt

private theorem total_le {n : ℕ} {f : ℕ → ℕ} (h : ∀ i < n, f i ≤ 1) :
    total n f ≤ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have h₁ := ih (fun i hi => h i (Nat.lt_succ_of_lt hi))
    have h₂ := h n n.lt_succ_self
    simp only [total]
    omega

private def pack : ℕ → (ℕ → ℕ) → ℕ
  | 0, _ => 0
  | n+1, f => f 0 + 65536 * pack n (fun i => f (i+1))

/-- Read one sixteen-bit digit of a packed degree vector. -/
def lane (w i : ℕ) := (w >>> (16*i)) % 65536

private theorem lane_div (w i : ℕ) : lane w i = w / 65536^i % 65536 := by
  rw [lane, Nat.shiftRight_eq_div_pow, pow_mul]
  rfl

private theorem lane_pack {n i : ℕ} (f : ℕ → ℕ) (hi : i<n)
    (hb : ∀ j<n, f j < 65536) : lane (pack n f) i = f i := by
  induction n generalizing i f with
  | zero => omega
  | succ n ih =>
    have h₀ := hb 0 (by omega)
    cases i with
    | zero => simp [lane, pack, Nat.mod_eq_of_lt h₀]
    | succ i =>
      rw [pack, lane_div, pow_succ', ← Nat.div_div_eq_div_mul,
        Nat.add_mul_div_left _ _ (by decide : 0 < 65536), Nat.div_eq_of_lt h₀, zero_add,
        ← lane_div]
      exact ih (fun j => f (j+1)) (by omega) (fun j hj => hb _ (by omega))

private theorem pack_add (n : ℕ) (f g : ℕ → ℕ) :
    pack n f + pack n g = pack n (fun i => f i + g i) := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [pack, ← ih]; omega

private theorem pack_mul (n c : ℕ) (f : ℕ → ℕ) :
    c * pack n f = pack n (fun i => c * f i) := by
  induction n generalizing f with
  | zero => simp [pack]
  | succ n ih => simp only [pack, ← ih]; ring

private theorem pack_zero (n : ℕ) : pack n (fun _ => 0) = 0 := by
  induction n <;> simp_all [pack]

private theorem total_pack (k n : ℕ) (f : ℕ → ℕ → ℕ) :
    total n (fun j => pack k (f j)) = pack k (fun i => total n (fun j => f j i)) := by
  induction n with
  | zero => simp [total, pack_zero]
  | succ n ih => rw [total, ih, pack_add]; rfl

/-- The predecessor mask on the bounded carrier, including the two endpoints. -/
def past (m a j : ℕ) :=
  if j = 0 then 0 else if j = m+1 then 2^(m+1)-1
  else if j ≤ m then 2 * FiveCover.row a (j-1) + 1 else 0

-- Four-bit lookup tables assign one digit or one group of four spread digits per nibble.
private def pop4 (v : ℕ) := (0x4332322132212110 >>> (4*(v%16))) % 16
private def pop (v : ℕ) := pop4 v + pop4 (v >>> 4) + pop4 (v >>> 8)
private def spread4 (v : ℕ) := (0x0001000100010001000100010001000000010001000000010001000100000000000100000001000100010000000100000001000000000001000100000000000000000001000100010000000100010000000000010000000100000001000000000000000000010001000000000001000000000000000000010000000000000000 >>> (64*(v%16))) % 2^64
private def spread (v : ℕ) :=
  spread4 v + (spread4 (v >>> 4) <<< 64) + (spread4 (v >>> 8) <<< 128)

private def bit (w i : ℕ) : ℕ := (w.testBit i).toNat

private theorem pop_spec : ∀ v : Fin 2048, pop v.val = total 11 (bit v.val) := by decide +kernel
private theorem spread_spec : ∀ v : Fin 2048, spread v.val = pack 11 (bit v.val) := by decide +kernel

/-- Pack the outgoing degrees in consecutive sixteen-bit digits. -/
def packedOut (m a : ℕ) := total (m+2) fun j => spread (past m a j)
/-- Pack the incoming degrees in consecutive sixteen-bit digits. -/
def packedIn (m a : ℕ) := pack 11 (fun j => pop (past m a j))

/-- Sum of powers of the affine degree weight at each bounded event. -/
def fastDegree (power m a : ℕ) : ℕ :=
  let score := packedOut m a + 16 * packedIn m a
  total (m+2) fun i => (1 + lane score i)^power

/-- The original full-profile census key. -/
def fastD := fastDegree 5

/-- Sum of cubic endpoint weights over all directed bounded relations. -/
def fastE (m a : ℕ) : ℕ :=
  let future := packedOut m a
  let prev := packedIn m a
  let source := future + 19 * prev
  let target := 233 * future + 1009 * prev
  total (m+2) fun j =>
    let incoming := past m a j
    let dst := lane target j
    total j fun i => if incoming.testBit i then (lane source i + dst)^3 else 0

theorem past_lt (m a j : ℕ) : past m a j < 2^j := by
  unfold past
  split
  · exact Nat.two_pow_pos _
  · rename_i hn
    split
    · rename_i ht
      rw [ht]
      have := Nat.two_pow_pos (m+1)
      omega
    · split
      · cases j with
        | zero => contradiction
        | succ j =>
          change 2 * ((a >>> FiveCover.offset j) % 2^j) + 1 < 2^(j+1)
          rw [pow_succ]
          have := Nat.mod_lt (a >>> FiveCover.offset j) (Nat.two_pow_pos j)
          omega
      · exact Nat.two_pow_pos _

theorem past_small {m : ℕ} (hm : m ≤ 9) (a j : ℕ) : past m a j < 2048 := by
  by_cases hj : j < m+2
  · exact (past_lt m a j).trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : j ≤ 11))
  · simp [past, show j≠0 by omega, show j≠m+1 by omega, show ¬ j ≤ m by omega]

private theorem past_high (m a : ℕ) {i j : ℕ} (hi : j ≤ i) :
    (past m a j).testBit i = false :=
  Nat.testBit_lt_two_pow ((past_lt m a j).trans_le (Nat.pow_le_pow_right (by decide) hi))

theorem past_rel (m a : ℕ) (i j : Fin (m+2)) :
    (past m a j.val).testBit i.val = true ↔ relBound m a i j := by
  have hjb := j.isLt
  unfold relBound addBoundsRel
  by_cases hj : j.val = 0
  · simp only [past, hj, ite_eq_left, Nat.zero_testBit, Bool.false_eq_true, false_iff]
    rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, h, _⟩) <;> omega
  by_cases ht : j.val = m+1
  · simp only [past, ite_eq_right hj, ite_eq_left ht, Nat.testBit_two_pow_sub_one, decide_eq_true_eq]
    constructor
    · intro hi
      exact Or.inr (Or.inl ⟨hi, ht⟩)
    · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨_, h, _⟩) <;> omega
  have hmid : 1 ≤ j.val ∧ j.val ≤ m := by omega
  by_cases hi : i.val = 0
  · simp [past, hj, ht, hmid.2, hi, Nat.testBit_zero, Nat.add_mod]
    change 0 < j.val
    omega
  obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hi
  have low (w : ℕ) : (2*w+1).testBit k.succ = w.testBit k := by
    rw [Nat.testBit_succ]
    congr 1
    omega
  constructor
  · intro h
    have hu : i.val < j.val := by
      by_contra! hh
      rw [past_high m a hh] at h
      contradiction
    refine Or.inr (Or.inr ⟨⟨by omega, by omega⟩, hmid, ?_⟩)
    change (FiveCover.row a (j.val-1)).testBit (i.val-1) = true
    simpa only [past, ite_eq_right hj, ite_eq_right ht, ite_eq_left hmid.2, low, hk, Nat.succ_sub_one] using h
  · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, h⟩)
    · contradiction
    · contradiction
    · change (FiveCover.row a (j.val-1)).testBit (i.val-1) = true at h
      simpa only [past, ite_eq_right hj, ite_eq_right ht, ite_eq_left hmid.2, low, hk, Nat.succ_sub_one] using h

private theorem total_extend {b n : ℕ} (hn : b ≤ n) (f : ℕ → ℕ)
    (hf : ∀ i, b ≤ i → f i = 0) : total b f = total n f := by
  induction n with
  | zero => have h : b=0 := by omega
            rw [h]
  | succ n ih =>
    by_cases h : b = n+1
    · rw [h]
    · rw [total, hf n (by omega), add_zero]
      exact ih (by omega)

/-- Population count of the low eleven bits for masks below 2048. -/
def pop11 (w : ℕ) : ℕ := pop w

/-- Read a bounded population count as the sum of its coordinate indicators. -/
theorem pop11_eq {n w : ℕ} (hn : n ≤ 11) (hw : w < 2^n) :
    pop11 w = ∑ i : Fin n, (w.testBit i.val).toNat := by
  have hsmall : w < 2048 := hw.trans_le (Nat.pow_le_pow_right (by decide : 0 < 2) hn)
  change pop w = ∑ i : Fin n, bit w i.val
  rw [pop_spec ⟨w, hsmall⟩, ← total_extend hn (bit w) (by
    intro i hi
    simp [bit, Nat.testBit_lt_two_pow (hw.trans_le (Nat.pow_le_pow_right (by decide) hi))]), total_fin]

private def futureDeg (m a i : ℕ) := total (m+2) fun j => bit (past m a j) i

private theorem bit_le (w i : ℕ) : bit w i ≤ 1 := by
  unfold bit
  cases w.testBit i <;> decide

private theorem future_le {m : ℕ} (hm : m ≤ 9) (a i : ℕ) : futureDeg m a i ≤ 11 :=
  (total_le fun j _ => bit_le (past m a j) i).trans (by omega)

private theorem incoming_le {m : ℕ} (hm : m ≤ 9) (a i : ℕ) : pop (past m a i) ≤ 11 := by
  rw [pop_spec ⟨_, past_small hm a i⟩]
  exact total_le fun j _ => bit_le _ j

private theorem bit_ite (m a : ℕ) (i j : Fin (m+2)) :
    bit (past m a j.val) i.val = if relBound m a i j then 1 else 0 := by
  by_cases h : relBound m a i j
  · simp [bit, h, (past_rel m a i j).mpr h]
  · have hz := Bool.eq_false_iff.mpr (fun hb => h ((past_rel m a i j).mp hb))
    simp [bit, h, hz]

private theorem future_eq (m a : ℕ) (i : Fin (m+2)) : futureDeg m a i = outDeg (relBound m a) i := by
  rw [futureDeg, total_fin]
  simp only [bit_ite]
  simp [outDeg]

private theorem incoming_eq {m : ℕ} (hm : m ≤ 9) (a : ℕ) (j : Fin (m+2)) :
    pop (past m a j) = inDeg (relBound m a) j := by
  rw [pop_spec ⟨_, past_small hm a j⟩,
    ← total_extend (b:=m+2) (n:=11) (by omega) _ (by
      intro i hi
      simp [bit, past_high m a (show j.val ≤ i by have h := j.isLt; omega)]), total_fin]
  simp only [bit_ite]
  simp [inDeg]

private theorem packedOut_eq {m : ℕ} (hm : m ≤ 9) (a : ℕ) : packedOut m a = pack 11 (futureDeg m a) := by
  unfold packedOut futureDeg
  rw [← total_pack]
  exact total_congr fun j _ => spread_spec ⟨_, past_small hm a j⟩

/-- Decode a weighted combination of both degree vectors on each event. -/
theorem weighted {m : ℕ} (hm : m ≤ 9) (a c d : ℕ) (hc : c ≤ 233) (hd : d ≤ 1009)
    (i : Fin (m+2)) : lane (c*packedOut m a + d*packedIn m a) i =
      c*outDeg (relBound m a) i + d*inDeg (relBound m a) i := by
  rw [packedOut_eq hm, packedIn, pack_mul, pack_mul, pack_add, lane_pack]
  · rw [future_eq, incoming_eq hm]
  · have hi := i.isLt
    omega
  · intro j _
    calc c*futureDeg m a j + d*pop (past m a j)
 ≤ 233*11 + 1009*11 := Nat.add_le_add (Nat.mul_le_mul hc (future_le hm a j))
          (Nat.mul_le_mul hd (incoming_le hm a j))
      _ < 65536 := by decide

/-- Packed lanes recover each degree pair independently of the chosen power. -/
theorem fastDegree_eq (power m a : ℕ) (hm : m ≤ 9) :
    fastDegree power m a =
      ((degreeProfile (relBound m a)).map (fun p => (1+p.1+16*p.2)^power)).sum := by
  rw [fastDegree, total_fin, degreeProfile, Multiset.map_map]
  change (∑ i : Fin (m+2), (1+lane (packedOut m a + 16*packedIn m a) i)^power) =
    ∑ i : Fin (m+2), (1+outDeg (relBound m a) i+16*inDeg (relBound m a) i)^power
  apply Finset.sum_congr rfl
  intro i _
  have h := weighted hm a 1 16 (by decide) (by decide) i
  simp only [one_mul] at h
  rw [h, Nat.add_assoc]

theorem fastD_eq (m a : ℕ) (hm : m ≤ 9) :
    fastD m a = ((degreeProfile (relBound m a)).map (fun p => (1+p.1+16*p.2)^5)).sum :=
  fastDegree_eq 5 m a hm

/-- Equality of degree profiles transfers to the executable vertex keys. -/
theorem fastD_of_degreeProfile {m n a b : ℕ} (hm : m ≤ 9) (hn : n ≤ 9)
    (h : degreeProfile (relBound m a) = degreeProfile (relBound n b)) : fastD m a = fastD n b := by
  rw [fastD_eq _ _ hm, fastD_eq _ _ hn, h]

/-- The executable vertex key is invariant under order isomorphism. -/
theorem fastD_of_iso {m n a b : ℕ} (hm : m ≤ 9) (hn : n ≤ 9)
    (e : relBound m a ≃r relBound n b) : fastD m a = fastD n b :=
  fastD_of_degreeProfile hm hn (degreeProfile_congr e)

/-- The packed edge key is the cubic endpoint moment over the bounded relation. -/
theorem fastE_eq (m a : ℕ) (hm : m ≤ 9) : fastE m a = DeckGraphs.edgeMoment (relBound m a) := by
  rw [fastE, total_fin, DeckGraphs.edgeMoment, Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro j _
  rw [total_extend (b:=j.val) (n:=m+2) (Nat.le_of_lt j.isLt) _ (by
    intro i hi
    simp [past_high m a hi]), total_fin]
  apply Finset.sum_congr rfl
  intro i _
  have hs := weighted hm a 1 19 (by decide) (by decide) i
  have ht := weighted hm a 233 1009 (by decide) (by decide) j
  simp only [one_mul] at hs
  simp only [past_rel, hs, ht, Nat.add_assoc]

/-- Relabeling both endpoints preserves the executable edge key. -/
theorem fastE_of_iso {m n a b : ℕ} (hm : m ≤ 9) (hn : n ≤ 9)
    (e : relBound m a ≃r relBound n b) : fastE m a = fastE n b := by
  rw [fastE_eq _ _ hm, fastE_eq _ _ hn]
  exact DeckGraphs.edgeMoment_of_iso e

#print axioms fastD_eq
#print axioms fastE_eq

end DeckParity.FiveDegrees

