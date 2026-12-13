import DDF.Foundations.InformationAndCoding
import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.Interop.FanoAndChannelCapacity

/-!
# Source coding and the channel converse

All lengths are binary and all entropies are in bits. Normalizing a Kraft
sum splits the redundancy into a divergence and a penalty for unused mass.
Counting the available leaves of a binary tree realizes the rounded lengths.
For a memoryless channel, the converse compares one source symbol with one
channel use and permits an arbitrary encoder of the entire source block.
-/

namespace DDF.DeepReality.ShannonSourceChannelSeparation

open Finset Filter
open scoped Topology
open DDF.Foundations.InformationAndCoding
open DDF.Interop.AlgorithmicInformationAndMDL
open DDF.Interop.FanoAndChannelCapacity

noncomputable section

variable {α β ι : Type*}

/-! ## Redundancy and its equality case -/

/-- Mean binary length on a finite source alphabet. -/
def averageLength (s : Finset α) (p : α → ℝ) (l : α → ℕ) : ℝ :=
  ∑ i ∈ s, p i * l i

/-- Total mass of the binary cylinders specified by the lengths. -/
def kraftMass (s : Finset α) (l : α → ℕ) : ℝ := ∑ i ∈ s, codingPrior (l i)

private theorem alphabet_nonempty {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p) :
    s.Nonempty := by
  by_contra h
  simpa [not_nonempty_iff_eq_empty.mp h] using hp.2

private theorem kraftMass_pos {s : Finset α} (hs : s.Nonempty) (l : α → ℕ) :
    0 < kraftMass s l := sum_pos (fun i _ ↦ codingPrior_pos (l i)) hs

/-- The probability law obtained by normalizing binary cylinder masses. -/
def kraftLaw (s : Finset α) (l : α → ℕ) (i : α) : ℝ :=
  codingPrior (l i) / kraftMass s l

private theorem kraftLaw_probability {s : Finset α} (hs : s.Nonempty) (l : α → ℕ) :
    IsProbabilityOn s (kraftLaw s l) := by
  have hK := kraftMass_pos hs l
  refine ⟨fun i _ ↦ (div_pos (codingPrior_pos _) hK).le, ?_⟩
  simp only [kraftLaw, ← sum_div]
  exact div_self hK.ne'

private theorem kraftLaw_support {s : Finset α} (hs : s.Nonempty) (p : α → ℝ) (l : α → ℕ) :
    SupportIncluded s p (kraftLaw s l) :=
  fun i _ _ ↦ div_pos (codingPrior_pos (l i)) (kraftMass_pos hs l)

/-- Exact redundancy, including when the code leaves Kraft mass unused. -/
theorem redundancy_identity {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p) (l : α → ℕ) :
    averageLength s p l - entropy s p =
      klDivergence s p (kraftLaw s l) - Real.logb 2 (kraftMass s l) := by
  have hs := alphabet_nonempty hp
  have hlog (i : α) : Real.logb 2 (kraftLaw s l i) =
      -(l i : ℝ) - Real.logb 2 (kraftMass s l) := by
    rw [kraftLaw, Real.logb_div (codingPrior_pos _).ne' (kraftMass_pos hs l).ne']
    have h := idealLength_codingPrior (l i)
    unfold idealLength at h
    linarith
  rw [klDivergence_eq_crossEntropy_sub_entropy hp (kraftLaw_support hs p l)]
  simp only [hlog, mul_sub, mul_neg, sum_sub_distrib, sum_neg_distrib, ← sum_mul, hp.2, one_mul,
    averageLength]
  ring

/-- Shannon's lower bound for any length assignment satisfying Kraft's inequality. -/
theorem source_coding_lower_bound {s : Finset α} {p : α → ℝ} {l : α → ℕ}
    (hp : IsProbabilityOn s p) (hK : kraftMass s l ≤ 1) :
    entropy s p ≤ averageLength s p l := by
  have hs := alphabet_nonempty hp
  have hdiv := klDivergence_nonneg hp (kraftLaw_probability hs l) (kraftLaw_support hs p l)
  have hlog := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) (kraftMass_pos hs l).le hK
  linarith [redundancy_identity hp l]

/-- Equality forces both saturation of Kraft's inequality and the prescribed dyadic masses.
Zero-probability symbols may be present in the source law. -/
theorem averageLength_eq_entropy_iff {s : Finset α} {p : α → ℝ} {l : α → ℕ}
    (hp : IsProbabilityOn s p) (hK : kraftMass s l ≤ 1) :
    averageLength s p l = entropy s p ↔ ∀ i ∈ s, p i = codingPrior (l i) := by
  have hs := alphabet_nonempty hp
  have hpos := kraftMass_pos hs l
  have hsup := kraftLaw_support hs p l
  have hq := kraftLaw_probability hs l
  constructor
  · intro heq
    have hdiv := klDivergence_nonneg hp hq hsup
    have hlog := Real.logb_nonpos (by norm_num : (1 : ℝ) < 2) hpos.le hK
    have hgap := redundancy_identity hp l
    have hfull := Real.eq_one_of_pos_of_logb_eq_zero (by norm_num : (1 : ℝ) < 2) hpos
      (show Real.logb 2 (kraftMass s l) = 0 by linarith)
    have hequal := (klDivergence_eq_zero_iff hp hq hsup).1 (by linarith)
    simpa [kraftLaw, hfull] using hequal
  · intro h
    unfold averageLength entropy
    exact sum_congr rfl fun i hi ↦ by
      rw [h i hi, entropyTerm_eq]
      have hk := idealLength_codingPrior (l i)
      unfold idealLength at hk
      rw [← hk]
      ring

/-- A prefix-free indexed encoder obeys the bound on its actual words. -/
theorem prefix_code_lower_bound {n : ℕ} {p : Fin n → ℝ} (hp : IsProbabilityOn univ p)
    {word : Fin n → List Bool} (hw : IsPrefixFree (List.ofFn word)) :
    entropy univ p ≤ averageLength univ p (fun i ↦ (word i).length) :=
  source_coding_lower_bound hp (indexed_kraft_inequality hw)

/-- The same lower bound and equality criterion hold for uniquely decodable encoders. -/
theorem uniquely_decodable_optimality {n : ℕ} {p : Fin n → ℝ} (hp : IsProbabilityOn univ p)
    (word : Fin n → List Bool) (hn : (List.ofFn word).Nodup)
    (hu : InformationTheory.IsUniquelyDecodable ((List.ofFn word).toFinset : Set (List Bool))) :
    let l := fun i ↦ (word i).length
    entropy univ p ≤ averageLength univ p l ∧
      (averageLength univ p l = entropy univ p ↔ ∀ i, p i = codingPrior (l i)) := by
  have hK : kraftMass univ (fun i ↦ (word i).length) ≤ 1 := by
    unfold kraftMass
    rw [sum_codingPrior_eq_list_sum word]
    exact kraft_mcmillan_inequality hn hu
  exact ⟨source_coding_lower_bound hp hK, by simpa using averageLength_eq_entropy_iff hp hK⟩

/-! ## Shannon lengths and the binary tree -/

/-- Round the information content up to a whole number of bits on the positive support. -/
def shannonLength (p : α → ℝ) (i : α) : ℕ := ⌈idealLength (p i)⌉₊

theorem shannon_kraft_bound {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p)
    (hs : ∀ i ∈ s, 0 < p i) : kraftMass s (shannonLength p) ≤ 1 := by
  apply le_trans (sum_le_sum (g := p) ?_) hp.2.le
  intro i hi
  rw [codingPrior_eq_rpow, ← Real.le_logb_iff_rpow_le (by norm_num) (hs i hi)]
  simpa only [shannonLength, idealLength, neg_neg] using neg_le_neg (Nat.le_ceil (idealLength (p i)))

/-- The strict upper bound follows by averaging the strict ceiling error on the support. -/
theorem shannon_upper_bound {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p)
    (hs : ∀ i ∈ s, 0 < p i) : averageLength s p (shannonLength p) < entropy s p + 1 := by
  calc
    _ < ∑ i ∈ s, p i * (idealLength (p i) + 1) := by
      apply sum_lt_sum_of_nonempty (alphabet_nonempty hp)
      intro i hi
      apply mul_lt_mul_of_pos_left _ (hs i hi)
      exact Nat.ceil_lt_add_one (neg_nonneg.mpr (Real.logb_nonpos (by norm_num)
        (hp.1 i hi) (hp.le_one hi)))
    _ = _ := by simp [mul_add, sum_add_distrib, hp.2, entropy, entropyTerm_eq, idealLength]

private def binaryLevel (k : ℕ) : Finset (List Bool) :=
  univ.image (fun v : List.Vector Bool k ↦ v.val)

private theorem mem_binaryLevel {w : List Bool} {k : ℕ} : w ∈ binaryLevel k ↔ w.length = k := by
  constructor
  · rintro hw
    obtain ⟨v, _, rfl⟩ := mem_image.mp hw
    exact v.property
  · intro hw
    exact mem_image.mpr ⟨⟨w, hw⟩, mem_univ _, rfl⟩

private theorem card_binaryLevel (k : ℕ) : (binaryLevel k).card = 2 ^ k := by
  unfold binaryLevel
  rw [card_image_of_injective _ (show Function.Injective (fun v : List.Vector Bool k ↦ v.val) from
    Subtype.val_injective), card_univ, card_vector, Fintype.card_bool]

/-- Among the words of length `k`, at most `2^(k - |w|)` extend each previously chosen
word `w`. If these upper bounds sum to less than the level size, a free word exists. -/
private theorem free_word {t : Finset α} (word : α → List Bool) (k : ℕ)
    (hslots : ∑ i ∈ t, 2 ^ (k - (word i).length) < 2 ^ k) :
    ∃ w : List Bool, w.length = k ∧ ∀ i ∈ t, ¬ word i <+: w := by
  classical
  let descendants (i : α) := (binaryLevel (k - (word i).length)).image (word i ++ ·)
  have hcard : (t.biUnion descendants).card < (binaryLevel k).card := by
    rw [card_binaryLevel]
    apply lt_of_le_of_lt card_biUnion_le
    exact (sum_le_sum fun i _ ↦ card_image_le.trans (card_binaryLevel _).le).trans_lt hslots
  obtain ⟨w, hw, hfree⟩ := exists_mem_notMem_of_card_lt_card hcard
  have hlen := mem_binaryLevel.mp hw
  refine ⟨w, hlen, ?_⟩
  rintro i hi ⟨tail, heq⟩
  have hsum := congrArg List.length heq
  simp only [List.length_append, hlen] at hsum
  exact hfree (mem_biUnion.mpr ⟨i, hi, mem_image.mpr
    ⟨tail, mem_binaryLevel.mpr (by omega), heq⟩⟩)

/-- Finite binary Kraft converse. Distinct indices receive incomparable words of
the specified lengths. The proof adds a longest remaining word at each extension. -/
theorem realize_kraft_lengths (s : Finset α) (l : α → ℕ) (hK : kraftMass s l ≤ 1) :
    ∃ word : α → List Bool, (∀ i ∈ s, (word i).length = l i) ∧
      ∀ i ∈ s, ∀ j ∈ s, word i <+: word j → i = j := by
  classical
  induction s using Finset.strongInductionOn with
  | _ s ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs
    · exact ⟨fun _ ↦ [], by simp, by simp⟩
    obtain ⟨a, ha, hmax⟩ := s.exists_max_image l hs
    let t := s.erase a
    have hmass : kraftMass t l + codingPrior (l a) = kraftMass s l :=
      s.sum_erase_add (fun i ↦ codingPrior (l i)) ha
    have hlt : kraftMass t l < 1 := by linarith [codingPrior_pos (l a)]
    obtain ⟨word, hlen, hprefix⟩ := ih t (erase_ssubset ha) hlt.le
    have hslots : ∑ i ∈ t, (2 : ℝ) ^ (l a - (word i).length) < 2 ^ l a := by
      calc
        _ = (2 : ℝ) ^ l a * kraftMass t l := by
          rw [kraftMass, mul_sum]
          apply sum_congr rfl
          intro i hi
          rw [hlen i hi, pow_sub₀ _ (by norm_num) (hmax i (mem_of_mem_erase hi))]
          simp [codingPrior]
        _ < _ := by simpa using mul_lt_mul_of_pos_left hlt (pow_pos (by norm_num : (0:ℝ) < 2) (l a))
    obtain ⟨w, hw, hfree⟩ := free_word word (l a) (t := t) (by exact_mod_cast hslots)
    refine ⟨fun i ↦ if i = a then w else word i, ?_, ?_⟩
    · intro i hi
      by_cases h : i = a
      · simpa [h] using hw
      · simpa [h] using hlen i (mem_erase.mpr ⟨h, hi⟩)
    · intro i hi j hj hp
      by_cases hia : i = a <;> by_cases hja : j = a
      · exact hia.trans hja.symm
      · have hjt : j ∈ t := mem_erase.mpr ⟨hja, hj⟩
        have hpre : w <+: word j := by simpa [hia, hja] using hp
        have heq := hpre.eq_of_length_le (by rw [hlen j hjt, hw]; exact hmax j hj)
        exact False.elim (hfree j hjt (heq ▸ List.prefix_refl _))
      · have hit : i ∈ t := mem_erase.mpr ⟨hia, hi⟩
        exact False.elim (hfree i hit (by simpa [hia, hja] using hp))
      · exact hprefix i (mem_erase.mpr ⟨hia, hi⟩) j (mem_erase.mpr ⟨hja, hj⟩)
          (by simpa [hia, hja] using hp)

/-- Actual prefix words realizing the Shannon lengths and the one-bit interval. -/
theorem exists_shannon_code {n : ℕ} {p : Fin n → ℝ} (hp : IsProbabilityOn univ p)
    (hs : ∀ i, 0 < p i) :
    ∃ word : Fin n → List Bool, IsPrefixFree (List.ofFn word) ∧
      (∀ i, (word i).length = shannonLength p i) ∧
      entropy univ p ≤ averageLength univ p (fun i ↦ (word i).length) ∧
      averageLength univ p (fun i ↦ (word i).length) < entropy univ p + 1 := by
  have hpos := fun i (_ : i ∈ (univ : Finset (Fin n))) ↦ hs i
  obtain ⟨word, hlen, hpre⟩ := realize_kraft_lengths _ _ (shannon_kraft_bound hp hpos)
  have hw : IsPrefixFree (List.ofFn word) := List.pairwise_ofFn.mpr fun i j hij ↦
    ⟨fun h ↦ hij.ne (hpre i (mem_univ _) j (mem_univ _) h),
     fun h ↦ hij.ne' (hpre j (mem_univ _) i (mem_univ _) h)⟩
  refine ⟨word, hw, fun i ↦ hlen i (mem_univ _), prefix_code_lower_bound hp hw, ?_⟩
  simpa only [funext (fun i ↦ hlen i (mem_univ _))] using shannon_upper_bound hp hpos

/-- For a law with null symbols, only its positive support needs codewords.
The mean length and entropy are still computed over the original alphabet. -/
theorem exists_shannon_code_on_support {s : Finset α} {p : α → ℝ} (hp : IsProbabilityOn s p) :
    ∃ word : α → List Bool,
      (∀ i ∈ s, 0 < p i → (word i).length = shannonLength p i) ∧
      (∀ i ∈ s, 0 < p i → ∀ j ∈ s, 0 < p j → word i <+: word j → i = j) ∧
      let L := averageLength s p (fun i ↦ (word i).length)
      entropy s p ≤ L ∧ L < entropy s p + 1 := by
  classical
  let t := s.filter (fun i ↦ 0 < p i)
  have hsub : t ⊆ s := filter_subset _ _
  have hzero (i : α) (hi : i ∈ s) (ht : i ∉ t) : p i = 0 :=
    le_antisymm (le_of_not_gt (fun h ↦ ht (mem_filter.mpr ⟨hi, h⟩))) (hp.1 i hi)
  have ht : IsProbabilityOn t p :=
    ⟨fun i hi ↦ hp.1 i (hsub hi), (sum_subset hsub hzero).trans hp.2⟩
  have hpos (i : α) (hi : i ∈ t) := (mem_filter.mp hi).2
  have hK := shannon_kraft_bound ht hpos
  obtain ⟨word, hlen, hpre⟩ := realize_kraft_lengths t _ hK
  have hH : entropy t p = entropy s p :=
    sum_subset hsub fun i hi h ↦ by simp [hzero i hi h, entropyTerm]
  have hL : averageLength t p (shannonLength p) = averageLength s p (fun i ↦ (word i).length) := by
    calc
      _ = averageLength t p (fun i ↦ (word i).length) :=
        sum_congr rfl fun i hi ↦ congrArg (fun k : ℕ ↦ p i * (k : ℝ)) (hlen i hi).symm
      _ = _ := sum_subset hsub fun i hi h ↦ by simp [hzero i hi h]
  exact ⟨word, fun i hi h ↦ hlen i (mem_filter.mpr ⟨hi, h⟩), fun i hi h j hj h' ↦
    hpre i (mem_filter.mpr ⟨hi, h⟩) j (mem_filter.mpr ⟨hj, h'⟩),
    hH ▸ hL ▸ source_coding_lower_bound ht hK, hH ▸ hL ▸ shannon_upper_bound ht hpos⟩

/-! ## Information available from independent uses of a channel -/

/-- Single-use capacity in bits, optimized over the entire input simplex. -/
def channelCapacity [Fintype ι] [Fintype β] (W : ι → Source β) : ℝ :=
  ⨆ q : Source ι, mutualInformation (channelJoint q.mass (fun a ↦ (W a).mass))

theorem mutualInformation_le_capacity [Fintype ι] [Nonempty ι] [Fintype β]
    (W : ι → Source β) (q : Source ι) :
    mutualInformation (channelJoint q.mass (fun a ↦ (W a).mass)) ≤ channelCapacity W := by
  obtain ⟨best, hbest⟩ := finite_channel_attains_maximum W
  exact le_ciSup ⟨_, Set.forall_mem_range.mpr hbest⟩ q

theorem channelCapacity_nonneg [Fintype ι] [Nonempty ι] [Fintype β] (W : ι → Source β) :
    0 ≤ channelCapacity W := by
  let q : Source ι := Convexity.StdSimplex.single (Classical.arbitrary ι)
  exact (mutualInformation_nonneg (channelJoint_isProbabilityOn q.isProbabilityOn
    (fun a ↦ (W a).isProbabilityOn))).trans (mutualInformation_le_capacity W q)

private theorem entropy_product [Fintype α] [Fintype β] {p : α → ℝ} {q : β → ℝ}
    (hp : IsProbabilityOn univ p) (hq : IsProbabilityOn univ q) :
    entropy univ (fun z : α × β ↦ p z.1 * q z.2) = entropy univ p + entropy univ q := by
  simp only [entropy, Fintype.sum_prod_type, entropyTerm_mul, sum_add_distrib,
    ← sum_mul, ← mul_sum, hq.2, hp.2, one_mul]

section Channel
variable {X Y Z : Type*} [Fintype X] [Fintype Y] [Fintype Z]
variable {p : X → ℝ} {u : X → Y → ℝ} {v : X → Z → ℝ}

omit [Fintype X] in
private theorem firstMarginal_channel (p : X → ℝ) (hu : ∀ x, IsProbabilityOn univ (u x)) :
    firstMarginal (channelJoint p u) = p := by
  funext x
  simp [firstMarginal, channelJoint, ← mul_sum, (hu x).2]

private theorem channel_information (p : X → ℝ) (hu : ∀ x, IsProbabilityOn univ (u x)) :
    mutualInformation (channelJoint p u) =
      entropy univ (secondMarginal (channelJoint p u)) - ∑ x, p x * entropy univ (u x) := by
  have hj : entropy univ (channelJoint p u) = entropy univ p + ∑ x, p x * entropy univ (u x) := by
    simp only [entropy, Fintype.sum_prod_type, channelJoint, entropyTerm_mul, sum_add_distrib,
      ← sum_mul, ← mul_sum, fun x ↦ (hu x).2, one_mul]
  rw [mutualInformation, conditionalEntropy, firstMarginal_channel p hu, hj]
  ring

/-- For conditionally independent outputs the conditional row entropies add.
Subadditivity of the output entropy then bounds their joint information. -/
private theorem information_pair_le (hp : IsProbabilityOn univ p)
    (hu : ∀ x, IsProbabilityOn univ (u x)) (hv : ∀ x, IsProbabilityOn univ (v x)) :
    mutualInformation (channelJoint p (fun x (z : Y × Z) ↦ u x z.1 * v x z.2)) ≤
      mutualInformation (channelJoint p u) + mutualInformation (channelJoint p v) := by
  let row (x : X) (z : Y × Z) := u x z.1 * v x z.2
  let out := secondMarginal (channelJoint p row)
  have hr (x : X) : IsProbabilityOn univ (row x) := product_isProbabilityOn (hu x) (hv x)
  have hsub := mutualInformation_nonneg (secondMarginal_isProbabilityOn
    (channelJoint_isProbabilityOn hp hr))
  change 0 ≤ entropy univ (firstMarginal out) - (entropy univ out -
    entropy univ (secondMarginal out)) at hsub
  have hfirst : firstMarginal out = secondMarginal (channelJoint p u) := by
    funext y
    change (∑ z, ∑ x, p x * (u x y * v x z)) = _
    rw [sum_comm]
    simp only [← mul_assoc, ← mul_sum, fun x ↦ (hv x).2, mul_one, secondMarginal, channelJoint]
  have hsecond : secondMarginal out = secondMarginal (channelJoint p v) := by
    funext z
    change (∑ y, ∑ x, p x * (u x y * v x z)) = _
    rw [sum_comm]
    simp only [← mul_sum, ← sum_mul, fun x ↦ (hu x).2, one_mul, secondMarginal, channelJoint]
  rw [hfirst, hsecond] at hsub
  change mutualInformation (channelJoint p row) ≤ _
  rw [channel_information p hr, channel_information p hu, channel_information p hv]
  have hadd (x : X) : entropy univ (row x) = _ := entropy_product (hu x) (hv x)
  simp only [hadd, mul_add, sum_add_distrib]
  dsimp only [out] at hsub
  linarith

/-- A deterministic encoder induces an input law on the channel alphabet. -/
private theorem encoded_information_le [Fintype ι] [Nonempty ι] (W : ι → Source Y)
    (hp : IsProbabilityOn univ p) (e : X → ι) :
    mutualInformation (channelJoint p (fun x ↦ (W (e x)).mass)) ≤ channelCapacity W := by
  classical
  let q (a : ι) := ∑ x, if e x = a then p x else 0
  have group (f : ι → ℝ) : ∑ a, q a * f a = ∑ x, p x * f (e x) := by
    simp only [q, sum_mul]
    rw [sum_comm]
    simp [ite_mul]
  have hq : IsProbabilityOn univ q := ⟨fun a _ ↦ sum_nonneg fun x _ ↦
    ite_nonneg (hp.1 x (mem_univ _)) le_rfl, by simpa [hp.2] using group (fun _ ↦ 1)⟩
  have h := mutualInformation_le_capacity W (Source.ofMass q hq)
  rw [Source.mass_ofMass, channel_information q (fun a ↦ (W a).isProbabilityOn), group] at h
  have hout : secondMarginal (channelJoint q (fun a ↦ (W a).mass)) =
      secondMarginal (channelJoint p (fun x ↦ (W (e x)).mass)) :=
    funext fun y ↦ group (fun a ↦ (W a).mass y)
  rwa [hout, ← channel_information p (fun x ↦ (W (e x)).isProbabilityOn)] at h

end Channel

/-- A block of length `n`, decomposed into its first symbol and its tail. -/
def Block (α : Type*) : ℕ → Type _
  | 0 => PUnit
  | n + 1 => α × Block α n

instance blockFintype [Fintype α] : (n : ℕ) → Fintype (Block α n)
  | 0 => inferInstanceAs (Fintype PUnit)
  | n + 1 => @instFintypeProd α (Block α n) _ (blockFintype n)

private theorem card_block [Fintype α] (n : ℕ) :
    Fintype.card (Block α n) = Fintype.card α ^ n := by
  induction n with
  | zero => exact (Fintype.card_punit).trans (pow_zero _).symm
  | succ n ih =>
    change Fintype.card (α × Block α n) = _
    rw [Fintype.card_prod, ih, pow_succ']

/-- Product law for independent coordinates with possibly different marginals. -/
def blockLaw : (n : ℕ) → (Fin n → α → ℝ) → Block α n → ℝ
  | 0, _, _ => 1
  | n + 1, f, z => f 0 z.1 * blockLaw n (fun i ↦ f i.succ) z.2

theorem blockLaw_probability (n : ℕ) (f : Fin n → α → ℝ) [Fintype α]
    (hf : ∀ i, IsProbabilityOn univ (f i)) : IsProbabilityOn univ (blockLaw n f) := by
  induction n with
  | zero => exact ⟨fun _ _ ↦ zero_le_one, by change (∑ _ : PUnit, (1:ℝ)) = 1; simp⟩
  | succ n ih => exact product_isProbabilityOn (hf 0) (ih _ (fun i ↦ hf i.succ))

private theorem entropy_iid [Fintype α] {p : α → ℝ} (hp : IsProbabilityOn univ p) (n : ℕ) :
    entropy univ (blockLaw n (fun _ ↦ p)) = n * entropy univ p := by
  induction n with
  | zero => change (∑ _ : PUnit, entropyTerm 1) = (0 : ℕ) * entropy univ p
            simp [entropyTerm]
  | succ n ih =>
    rw [show entropy univ (blockLaw (n + 1) (fun _ ↦ p)) = _ from
      entropy_product hp (blockLaw_probability n (fun _ ↦ p) (fun _ ↦ hp)), ih, Nat.cast_succ]
    ring

/-- Joint law of a message and the received block under a memoryless channel. -/
def transmission {X : Type*} (W : ι → Source β) (p : X → ℝ) (n : ℕ) (enc : X → Fin n → ι) :=
  channelJoint p (fun x ↦ blockLaw n (fun i ↦ (W (enc x i)).mass))

private theorem transmission_probability {X : Type*} [Fintype X] [Fintype β]
    (W : ι → Source β) {p : X → ℝ} (hp : IsProbabilityOn univ p) (n : ℕ) (enc : X → Fin n → ι) :
    IsProbabilityOn univ (transmission W p n enc) :=
  channelJoint_isProbabilityOn hp (fun x ↦ blockLaw_probability _ _ (fun i ↦ (W (enc x i)).isProbabilityOn))

/-- Even correlated channel inputs chosen from the whole message convey at most
`n` times the single-use capacity across `n` independent uses. -/
theorem block_information_le_capacity {X : Type*} [Fintype X] [Fintype β] [Fintype ι] [Nonempty ι]
    (W : ι → Source β) {p : X → ℝ} (hp : IsProbabilityOn univ p) (n : ℕ) (enc : X → Fin n → ι) :
    mutualInformation (transmission W p n enc) ≤ n * channelCapacity W := by
  induction n with
  | zero =>
    have hr (x : X) : IsProbabilityOn univ (blockLaw 0 (fun i ↦ (W (enc x i)).mass)) :=
      blockLaw_probability _ _ (fun i ↦ (W (enc x i)).isProbabilityOn)
    rw [transmission, channel_information p hr]
    change entropy (univ : Finset PUnit) (fun _ ↦ ∑ x, p x * 1) -
      ∑ x, p x * entropy (univ : Finset PUnit) (fun _ ↦ 1) ≤ _
    simp [hp.2, entropy, entropyTerm]
  | succ n ih =>
    have hpair := information_pair_le hp (fun x ↦ (W (enc x 0)).isProbabilityOn)
      (fun x ↦ blockLaw_probability n _ (fun i ↦ (W (enc x i.succ)).isProbabilityOn))
    calc
      _ ≤ _ := hpair
      _ ≤ channelCapacity W + n * channelCapacity W :=
        add_le_add (encoded_information_le W hp (fun x ↦ enc x 0)) (ih (fun x i ↦ enc x i.succ))
      _ = _ := by rw [Nat.cast_succ]; ring

/-! ## Fano's bound per transmitted source symbol -/

/-- Block error for a deterministic decoder of an independent, identically distributed source. -/
def blockError [Fintype α] [Fintype β] (W : ι → Source β) (p : α → ℝ) (n : ℕ)
    (enc : Block α n → Fin n → ι) (dec : Block β n → Block α n) : ℝ := by
  classical
  exact decodingError dec (transmission W (blockLaw n (fun _ ↦ p)) n enc)

/-- A finite-block converse in bits per use. The binary entropy term is relaxed
by a factor of the block length, which still vanishes at zero error. -/
theorem source_entropy_le_capacity_add_error [Fintype α] [Fintype β] [Fintype ι] [Nonempty ι]
    (W : ι → Source β) {p : α → ℝ} (hp : IsProbabilityOn univ p)
    (hα : 2 ≤ Fintype.card α) {n : ℕ} (hn : n ≠ 0)
    (enc : Block α n → Fin n → ι) (dec : Block β n → Block α n) :
    let e := blockError W p n enc dec
    entropy univ p ≤ channelCapacity W + binaryEntropy e + e * Real.logb 2 (Fintype.card α) := by
  classical
  let law := blockLaw n (fun _ ↦ p)
  let j := transmission W law n enc
  let e := blockError W p n enc dec
  have hLaw := blockLaw_probability n (fun _ ↦ p) (fun _ ↦ hp)
  have hj : IsProbabilityOn univ j := transmission_probability W hLaw n enc
  have he : e ∈ Set.Icc 0 1 := decodingError_mem_unitInterval dec hj
  have hcard : 2 ≤ Fintype.card (Block α n) := by
    rw [card_block]
    exact hα.trans (Nat.le_self_pow hn _)
  have hf := fano_inequality dec hj hcard
  change conditionalEntropy j ≤ binaryEntropy e + e * _ at hf
  have hlog : Real.logb 2 ((Fintype.card (Block α n) - 1 : ℕ) : ℝ) ≤
      n * Real.logb 2 (Fintype.card α) := by
    calc
      _ ≤ Real.logb 2 (Fintype.card (Block α n)) := by
        apply Real.logb_le_logb_of_le (by norm_num)
        · exact_mod_cast (show 0 < Fintype.card (Block α n) - 1 by omega)
        · exact_mod_cast Nat.sub_le (Fintype.card (Block α n)) 1
      _ = _ := by rw [card_block, Nat.cast_pow, Real.logb_pow]
  have hmi := block_information_le_capacity W hLaw n enc
  have hm : firstMarginal j = law :=
    firstMarginal_channel law (fun x ↦ blockLaw_probability n _ (fun i ↦ (W (enc x i)).isProbabilityOn))
  change entropy univ (firstMarginal j) - conditionalEntropy j ≤ n * channelCapacity W at hmi
  rw [hm, entropy_iid hp n] at hmi
  have hn₁ : (1 : ℝ) ≤ n := by exact_mod_cast Nat.one_le_iff_ne_zero.mpr hn
  have hb := mul_le_mul_of_nonneg_right hn₁ (binaryEntropy_nonneg he)
  apply le_of_mul_le_mul_left (a := (n : ℝ)) _ (by linarith)
  nlinarith only [hf, hmi, mul_le_mul_of_nonneg_left hlog he.1, hb]

/-- Reliable transmission of an IID finite source over one memoryless channel
use per source symbol requires its entropy in bits to be at most capacity. -/
theorem reliable_transmission_converse [Fintype α] [Fintype β] [Fintype ι] [Nonempty ι]
    (W : ι → Source β) {p : α → ℝ} (hp : IsProbabilityOn univ p)
    (enc : ∀ n, Block α (n + 1) → Fin (n + 1) → ι)
    (dec : ∀ n, Block β (n + 1) → Block α (n + 1))
    (hreliable : Tendsto (fun n ↦ blockError W p (n + 1) (enc n) (dec n)) atTop (𝓝 0)) :
    entropy univ p ≤ channelCapacity W := by
  by_cases hs : Fintype.card α ≤ 1
  · have hn := alphabet_nonempty hp
    have hmax := (uniform_maximizes hp hn).trans_eq (entropy_uniform hn)
    have hlog : Real.logb 2 (Fintype.card α) ≤ 0 :=
      Real.logb_nonpos (by norm_num) (by positivity) (by exact_mod_cast hs)
    exact (hmax.trans hlog).trans (channelCapacity_nonneg W)
  have hα : 2 ≤ Fintype.card α := by omega
  let e := fun n ↦ blockError W p (n + 1) (enc n) (dec n)
  have hcont : Continuous binaryEntropy := Real.binEntropy_continuous.div_const _
  have hbin : Tendsto (fun n ↦ binaryEntropy (e n)) atTop (𝓝 0) := by
    have hzero : binaryEntropy 0 = 0 := by simp [binaryEntropy]
    simpa only [hzero, Function.comp_def] using (hcont.tendsto 0).comp hreliable
  have hlim : Tendsto (fun n ↦ channelCapacity W + binaryEntropy (e n) +
      e n * Real.logb 2 (Fintype.card α)) atTop (𝓝 (channelCapacity W)) := by
    simpa using (tendsto_const_nhds (x := channelCapacity W)).add hbin |>.add
      (hreliable.mul_const (Real.logb 2 (Fintype.card α)))
  exact ge_of_tendsto' hlim fun n ↦
    source_entropy_le_capacity_add_error W hp hα (Nat.succ_ne_zero n) (enc n) (dec n)

/-! ## Sharpness and counterexamples -/

/-- The binary words 0, 10 and 11 attain exactly three halves of a bit. -/
theorem three_word_optimum :
    let l := fun i ↦ (threeModelCode i).length
    let p := fun i ↦ codingPrior (l i)
    IsPrefixFree (List.ofFn threeModelCode) ∧
      entropy univ p = 3 / 2 ∧ averageLength univ p l = 3 / 2 := by
  dsimp only
  refine ⟨complete_three_word_code.1, ?_, ?_⟩
  · rw [entropy_codingPrior]
    norm_num [threeModelCode, codingPrior, Fin.sum_univ_succ]
  · norm_num [averageLength, threeModelCode, codingPrior, Fin.sum_univ_succ]

/-- Without Kraft's condition two empty descriptions appear to beat the entropy of a fair bit. -/
theorem empty_words_counterexample :
    kraftMass univ (fun _ : Bool ↦ 0) = 2 ∧
      averageLength univ fairBit (fun _ ↦ 0) < entropy univ fairBit := by
  have hh := entropy_bool_eq fairBit_isProbabilityOn.2
  rw [hh.trans binaryEntropy_half]
  norm_num [kraftMass, codingPrior, averageLength, Fintype.sum_bool]

/-- A zero-mass symbol shows why Shannon rounding must use the positive support.
Rounding the totalized logarithm on the full alphabet assigns two empty words. -/
theorem null_symbol_counterexample :
    let p : Bool → ℝ := fun b ↦ if b then 1 else 0
    IsProbabilityOn univ p ∧ entropy univ p = 0 ∧ kraftMass univ (shannonLength p) = 2 := by
  dsimp only
  refine ⟨⟨fun b _ ↦ by cases b <;> norm_num, by norm_num [Fintype.sum_bool]⟩, ?_, ?_⟩
  · norm_num [entropy, entropyTerm, Fintype.sum_bool]
  · norm_num [kraftMass, shannonLength, idealLength, codingPrior, Fintype.sum_bool]

/-- The general capacity agrees with the capacity of a binary symmetric channel. -/
theorem channelCapacity_bsc {ε : ℝ} (hε : ε ∈ Set.Icc 0 1) :
    channelCapacity (fun a ↦ Source.ofMass (bscRow ε a) (bscRow_isProbabilityOn hε a)) =
      bscCapacity ε := by
  unfold channelCapacity bscCapacity
  simp only [Source.mass_ofMass]
  apply congrArg sSup
  ext r
  constructor
  · rintro ⟨q, rfl⟩
    exact ⟨q.mass, q.isProbabilityOn, rfl⟩
  · rintro ⟨p, hp, rfl⟩
    refine ⟨Source.ofMass p hp, ?_⟩
    change mutualInformation (channelJoint (Source.ofMass p hp).mass (bscRow ε)) = _
    rw [Source.mass_ofMass]
    rfl

/-- A fair source cannot be transmitted reliably through independent fair flips,
for any choice of block encoders and decoders. -/
theorem fair_noise_precludes_reliability
    (enc : ∀ n, Block Bool (n + 1) → Fin (n + 1) → Bool)
    (dec : ∀ n, Block Bool (n + 1) → Block Bool (n + 1)) :
    let hε : (1 / 2 : ℝ) ∈ Set.Icc 0 1 := ⟨by norm_num, by norm_num⟩
    let W := fun a ↦ Source.ofMass (bscRow (1 / 2) a) (bscRow_isProbabilityOn hε a)
    ¬ Tendsto (fun n ↦ blockError W fairBit (n + 1) (enc n) (dec n)) atTop (𝓝 0) := by
  intro hε W h
  have hc := reliable_transmission_converse W fairBit_isProbabilityOn enc dec h
  dsimp only [W] at hc
  rw [channelCapacity_bsc hε, bscCapacity_eq hε, entropy_bool_eq fairBit_isProbabilityOn.2] at hc
  change binaryEntropy (1 / 2) ≤ 1 - binaryEntropy (1 / 2) at hc
  rw [binaryEntropy_half] at hc
  norm_num at hc

end

end DDF.DeepReality.ShannonSourceChannelSeparation
