import DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure.Verify

/-!
# From finite credit certificates to Poonen weights

Each coordinate of a subset is represented by the corresponding binary digit.
The proof uses the full stable-test definition, including tests omitting the empty
set. No assumption on the shape of a separating test is needed.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.KemenyCaptureAndSingleBitConvexity

set_option maxHeartbeats 5000000
set_option maxRecDepth 10000

def decode (n i : ℕ) : Finset (Fin n) := Finset.univ.filter fun j => i.testBit j.val

theorem decode_union (n a b : ℕ) : decode n (a ||| b) = decode n a ∪ decode n b := by
  ext i
  simp [decode]

theorem decode_bijective (n : ℕ) :
    Function.Bijective (fun i : Fin (2^n) => decode n i.val) := by
  refine (Fintype.bijective_iff_injective_and_card _).mpr ⟨?_, by simp⟩
  intro x y he
  apply Fin.ext
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases hi : i < n
  · have h : (⟨i,hi⟩ : Fin n) ∈ decode n x.val ↔ (⟨i,hi⟩ : Fin n) ∈ decode n y.val := by
      rw [show decode n x.val = decode n y.val from he]
    simpa [decode] using h
  · have hni : 2^n ≤ 2^i := Nat.pow_le_pow_right (by decide) (by omega)
    rw [Nat.testBit_lt_two_pow (x.isLt.trans_le hni), Nat.testBit_lt_two_pow (y.isLt.trans_le hni)]

def share {n : ℕ} (w : Fin n → ℕ) (s : Finset (Fin n)) : ℤ :=
  ∑ j, (w j : ℤ) * (if j ∈ s then (1 : ℤ) else -1)

theorem share_sum {n : ℕ} (w : Fin n → ℕ) (B : Family (Fin n)) :
    (∑ s ∈ B, share w s) = ∑ j, (w j : ℤ) * frequencyRow B j := by
  change (∑ s ∈ B, ∑ j, (w j : ℤ) * (if j ∈ s then (1 : ℤ) else -1)) =
    ∑ j, (w j : ℤ) * ∑ s ∈ B, (if j ∈ s then (1 : ℤ) else -1)
  rw [Finset.sum_comm]
  simp only [Finset.mul_sum]

theorem credit_formula {n : ℕ} (w : Fin n → ℕ) (B : Family (Fin n)) {p m : ℕ}
    (arith : ∀ i : Fin (2^n), (byte p i.val : ℤ) - byte m i.val = share w (decode n i.val)) :
    (leftCredit (fun i => decode n i ∈ B) (2^n) p m 0 : ℤ) -
      (∑ i ∈ Finset.range (2^n), (byte m i : ℤ)) = ∑ s ∈ B, share w s := by
  unfold leftCredit
  push_cast
  rw [← Finset.sum_sub_distrib, ← Fin.sum_univ_eq_sum_range]
  calc
    _ = ∑ i : Fin (2^n), if decode n i.val ∈ B then share w (decode n i.val) else 0 := by
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : decode n i.val ∈ B
      · simp [hi, arith i]
      · simp [hi]
    _ = ∑ s : Finset (Fin n), if s ∈ B then share w s else 0 :=
      Equiv.sum_comp (Equiv.ofBijective _ (decode_bijective n))
        (fun s => if s ∈ B then share w s else 0)
    _ = _ := by rw [← Finset.sum_filter]; simp

def localFamily (n G : ℕ) : Family (Fin n) :=
  ((Finset.range (2^n)).filter fun i => G.testBit i).image (decode n)

theorem checked_weight {n G p m k code need : ℕ} (w : Fin n → ℕ)
    (nonzero : ∃ j, 0 < w j)
    (glt : G < 2^(2^n))
    (arith : ∀ i : Fin (2^n), (byte p i.val : ℤ) - byte m i.val = share w (decode n i.val))
    (cost : ∑ i ∈ Finset.range (2^n), byte m i = need)
    (ok : replay (2^n) G p m k code 0 0 need = true) :
    ¬ HasStrictSeparator (localFamily n G) := by
  rw [← poonen_nonFC_iff_strict_separator]
  intro fail
  apply fail
  obtain ⟨j,hj⟩ := nonzero
  refine ⟨fun x => (w x : ℝ), fun _ => Nat.cast_nonneg _, ⟨j, by change (0 : ℝ) < (w j : ℝ); exact_mod_cast hj⟩, ?_⟩
  intro B hB
  have stable (a b : ℕ) (ha : decode n a ∈ B) (hb : G.testBit b = true) :
      decode n (a ||| b) ∈ B := by
    rw [decode_union]
    apply hB.2 _ ha
    have blt : b < 2^n := by
      by_contra! h
      have h' := Nat.testBit_lt_two_pow (glt.trans_le (Nat.pow_le_pow_right (by decide) h))
      simp [hb] at h'
    exact Finset.mem_image.mpr ⟨b, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr blt, hb⟩, rfl⟩
  have closed (a b : ℕ) (ha : decode n a ∈ B) (hb : decode n b ∈ B) :
      decode n (a ||| b) ∈ B := by
    rw [decode_union]
    exact hB.1 _ ha _ hb
  have h := replay_sound (fun i => decode n i ∈ B) closed stable (by simp) (by simp) ok
  rw [← cost] at h
  have h' : 0 ≤ ∑ s ∈ B, share w s := by
    rw [← credit_formula w B arith]
    apply sub_nonneg.mpr
    exact_mod_cast h
  rw [share_sum] at h'
  change (0 : ℝ) ≤ ∑ j, (w j : ℝ) * (frequencyRow B j : ℝ)
  exact_mod_cast h'

/-- The deletion bound keeps its integer remainder at every step. -/
theorem deletion_bound {n b c : ℕ} (h : fcFour n ≤ b)
    (arith : (n+1)*b + 4*c < (n+1)*c + (n+1)) (hn : 3 < n) :
    fcFour (n+1) ≤ c := by
  rw [fc_four_forcing_threshold]
  intro H hU hsize hdef
  have sep := (deficient_extension_iff_strict_separator _).mp hdef
  obtain ⟨v, _, hdeg⟩ := (fourUniform_degree_sum_and_min_degree H hU).2 (by omega)
  obtain ⟨hc, hu, hs⟩ := subfamily_and_vertex_deletion_preserve_nonFC.2 v H
  have small : (deleteVertexFamily v H).card < b := by
    by_contra! hb
    exact (fc_four_forcing_threshold n b).mp h _ (hu hU) hb
      ((deficient_extension_iff_strict_separator _).mpr (hs sep))
  have hv : H.card + 1 ≤ b + vertexDegree H v := by omega
  have hp := Nat.mul_le_mul_left (n+1) hv
  have hq := Nat.mul_le_mul_left (n-3) hsize
  have he : n-3 + 4 = n+1 := by omega
  nlinarith

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure



/-!
# A small verified search for graph representatives

On six points a four-set is the complement of an edge. Encode the edge set by
fifteen bits, and choose a labeling that maximizes that number. An improving
permutation rules a code out. The search below visits all vectors of exactly
the requested Hamming weight. The list of permutations need not generate the
symmetric group for soundness.
-/

namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure

set_option maxHeartbeats 8000000
set_option maxRecDepth 10000

def pack (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if f i then 2^i else 0) + pack f i

def tally (f : ℕ → Bool) : ℕ → ℕ
  | 0 => 0
  | i+1 => (if f i then 1 else 0) + tally f i

theorem pack_lt (f : ℕ → Bool) (n : ℕ) : pack f n < 2^n := by
  induction n with
  | zero => simp [pack]
  | succ i ih =>
    rw [pack, pow_succ]
    split <;> omega

theorem pack_bit (f : ℕ → Bool) {i n : ℕ} (hi : i < n) : (pack f n).testBit i = f i := by
  induction n with
  | zero => omega
  | succ j ih =>
    rw [pack]
    rcases Nat.eq_or_lt_of_le (show i ≤ j by omega) with rfl | h
    · have hn := Nat.testBit_lt_two_pow (pack_lt f i)
      cases hy : f i <;> simp [Nat.testBit_two_pow_add_eq, hn]
    · cases hy : f j <;> simp [Nat.testBit_two_pow_add_gt h, ih h]

theorem tally_eq (f : ℕ → Bool) (n : ℕ) :
    tally f n = ((Finset.range n).filter fun i => f i).card := by
  induction n with
  | zero => simp [tally]
  | succ i ih =>
    rw [tally, ih, Finset.range_add_one, Finset.filter_insert]
    cases hf : f i <;> simp [Nat.add_comm]

def digit (q i : ℕ) : ℕ := (q >>> (4*i)) &&& 15

def improves (x q : ℕ) : ℕ → Bool
  | 0 => false
  | i+1 => if x.testBit (digit q i) == x.testBit i then improves x q i
    else x.testBit (digit q i)

theorem improves_sound {x q n : ℕ} (h : improves x q n = true) :
    pack (fun i => x.testBit i) n < pack (fun i => x.testBit (digit q i)) n := by
  induction n with
  | zero => simp [improves] at h
  | succ i ih =>
    rw [improves] at h
    rw [pack, pack]
    by_cases he : x.testBit (digit q i) = x.testBit i
    · simp only [he, beq_self_eq_true, ↓reduceIte] at h ⊢
      exact Nat.add_lt_add_left (ih h) _
    · have ht : x.testBit (digit q i) = true := by simpa [he] using h
      have hf : x.testBit i = false := by
        cases hi : x.testBit i
        · rfl
        · exact (he (ht.trans hi.symm)).elim
      have hlt := pack_lt (fun i => x.testBit i) i
      simp only [ht, hf, Bool.false_eq_true, ↓reduceIte, zero_add]
      omega

def walk (ok : ℕ → Bool) : ℕ → ℕ → ℕ → Bool
  | 0, k, x => k != 0 || ok x
  | i+1, k, x =>
    decide (i+1 < k) || (walk ok i k x && (k == 0 || walk ok i (k-1) (2^i+x)))

theorem walk_sound {ok : ℕ → Bool} {n k x : ℕ} (f : ℕ → Bool)
    (h : walk ok n k x = true) (hw : tally f n = k) : ok (pack f n + x) = true := by
  have hle (i : ℕ) : tally f i ≤ i := by
    rw [tally_eq]
    simpa using Finset.card_filter_le (Finset.range i) (fun j => f j = true)
  induction n generalizing k x with
  | zero => simp [tally] at hw; simp [walk, ← hw] at h; simpa [pack] using h
  | succ i ih =>
    have hki := hle (i+1)
    rw [hw] at hki
    have hk : ¬ i+1 < k := by omega
    simp only [walk, hk, decide_false, Bool.false_or, Bool.and_eq_true, Bool.or_eq_true,
      beq_iff_eq] at h
    rw [tally] at hw
    rw [pack]
    cases hi : f i
    · simp only [hi, Bool.false_eq_true, ↓reduceIte, zero_add] at hw
      simpa using ih h.1 hw
    · simp only [hi, ↓reduceIte] at hw
      have hh := h.2.resolve_left (by omega)
      have hit := ih hh (by omega)
      simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hit

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure



namespace DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- The fifteen four-sets ordered by the reverse lexicographic list of their
complements. Each byte is a six-bit subset. -/
def edge (i : ℕ) := decode 6 (byte 312718483862725607058731050929166095 i)

def pattern (x : ℕ) : Family (Fin 6) :=
  ((Finset.range 15).filter fun i => x.testBit i).image edge

def representatives : List ℕ :=
  [28819, 28882, 28888, 29191, 29315, 29318, 29324, 29457, 29458, 29460, 29473,
   30794, 31235, 31298, 31300, 31304, 31489, 31496, 31504, 31520, 31552, 31616,
   32260, 32512]

/-- Each pair encodes a vertex permutation and its action on edge indices. -/
def moves : List (ℕ × ℕ) :=
  [(5517825, 1051721203381973520), (5517600, 1003381967242617360),
   (5514000, 1066713786315052080), (5456400, 1070672088572178945),
   (4534800, 1070919482464223520), (3298305, 1042188292105446165),
   (5456385, 1051457316563792385), (3231810, 347786181308499480),
   (4534560, 1003365474316480800), (2102580, 146283531397119645),
   (5379120, 918411240730265955)]

def accepted (x : ℕ) : Bool :=
  moves.any (fun r => improves x r.2 15) || representatives.contains x

end DDF.UnifiedReality.CombinatoricsAndGraphs.FranklFourSets.FCStructure
