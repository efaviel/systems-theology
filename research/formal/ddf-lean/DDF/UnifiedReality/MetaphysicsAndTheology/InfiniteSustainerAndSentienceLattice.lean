import DDF.Interop.AlgorithmicInformationAndMDL
import DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
import DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions
import DDF.Reality.TypedBridgeConstitution
import Mathlib.Data.Nat.Nth

/-!
# Infinite sustainer and sentience evidence in systems theology

A prefix description selects a law in a shared language. Population size is an input
to its interpretation. The MDL comparisons hold the conditional data code fixed.
The cutoff and whitelist bounds quantify over alternative prefix encodings.

The eight coordinates follow Crump, Browning, Schnell, Burn and Birch (2022),
*Sentience in decapod crustaceans*, https://doi.org/10.51291/2377-7478.1691.
Membership means that a criterion has been confirmed in the supplied record.
The three-tier decision rule below is a modeling choice for this panel. Taxon names
label worked profiles. Empirical confidence and taxon-wide prevalence require data.
-/

namespace DDF.UnifiedReality.MetaphysicsAndTheology.InfiniteSustainerAndSentienceLattice

open DDF.Interop.AlgorithmicInformationAndMDL
open DDF.FrontierDiscovery.FifthHingePreHumanAnimalPainAndFullHiddenness
open DDF.Reality.TypedBridgeConstitution
open MeasureTheory ProbabilityTheory Filter

/-! ## Binary descriptions and named restoration -/

/-- An indexed code is unambiguous even when one description is only a prefix of another. -/
def PrefixIdentifies {ι : Type*} (enc : ι → List Bool) : Prop :=
  ∀ ⦃i j⦄, enc i <+: enc j → i = j

private theorem sample_prefixFree {ι : Type*} {enc : ι → List Bool}
    (h : PrefixIdentifies enc) {xs : List ι} (hx : xs.Nodup) :
    IsPrefixFree (xs.map enc) := by
  apply List.pairwise_map.mpr
  exact hx.imp fun hne => ⟨fun hp => hne (h hp), fun hp => hne (h hp).symm⟩

/-- A concrete self-delimiting threshold parameter. -/
def unaryCutoff : ℕ → List Bool
  | 0 => [false]
  | n + 1 => true :: unaryCutoff n

theorem unaryCutoff_prefixIdentifies : PrefixIdentifies unaryCutoff := by
  intro i
  induction i with
  | zero => intro j h; cases j with
            | zero => rfl
            | succ j => exact Bool.noConfusion (List.cons_prefix_cons.mp h).1
  | succ i ih =>
    intro j h
    cases j with
    | zero => exact Bool.noConfusion (List.cons_prefix_cons.mp h).1
    | succ j => exact congrArg Nat.succ (ih (List.cons_prefix_cons.mp h).2)

set_option genSizeOfSpec false in
inductive RestorationPolicy where
  | saturated
  | cutoff (cap : ℕ)
  deriving DecidableEq

def w_univ : List Bool := [false]

def RestorationPolicy.word (enc : ℕ → List Bool) : RestorationPolicy → List Bool
  | .saturated => w_univ
  | .cutoff cap => true :: enc cap

theorem restoration_language_prefixIdentifies {enc : ℕ → List Bool} (h : PrefixIdentifies enc) :
    PrefixIdentifies (RestorationPolicy.word enc) := by
  intro i j hp
  cases i <;> cases j
  · rfl
  · exact Bool.noConfusion (List.cons_prefix_cons.mp hp).1
  · exact Bool.noConfusion (List.cons_prefix_cons.mp hp).1
  · exact congrArg RestorationPolicy.cutoff (h (List.cons_prefix_cons.mp hp).2)

/-- Read a single policy as a codeword and a bearer-to-recipient relation on the same domain. -/
def interpret {α : Type*} (policy : RestorationPolicy) (enc : ℕ → List Bool)
    (sentient : α → Prop) (index : α → ℕ) : List Bool × (α → α → Prop) :=
  (policy.word enc, fun x y => sentient x ∧ y = x ∧
    match policy with
    | .saturated => True
    | .cutoff cap => index x ≤ cap)

/-- Every eligible bearer is restored to itself, at exactly the same rule cost on both carriers.
The two carriers, eligibility predicates and indexing schemes can all differ. -/
theorem universal_saturated_law_zero_marginal_cost {α β : Type*}
    (s : α → Prop) (t : β → Prop) (a : α → ℕ) (b : β → ℕ) (dataBits : ℝ) :
    let A := interpret .saturated unaryCutoff s a
    let B := interpret .saturated unaryCutoff t b
    (∀ x y, A.2 x y ↔ s x ∧ y = x) ∧ (∀ x y, B.2 x y ↔ t x ∧ y = x) ∧
    A.1 = w_univ ∧ B.1 = w_univ ∧
    mdl B.1.length dataBits - mdl A.1.length dataBits = 0 ∧
    codingPrior B.1.length / codingPrior A.1.length = 1 := by
  exact ⟨fun _ _ => by simp [interpret], fun _ _ => by simp [interpret], rfl, rfl,
    sub_self _, div_self (codingPrior_pos _).ne'⟩

/-- Both the multiplicative population experiment and the countably infinite extension. -/
theorem finite_scaling_and_countable_extension (n k : ℕ) (dataBits : ℝ) :
    let word (α : Type) (rank : α → ℕ) := (interpret .saturated unaryCutoff (fun _ => True) rank).1
    let old := word (Fin n) Fin.val
    let scaled := word (Fin (k * n)) Fin.val
    let unlimited := word ℕ id
    mdl scaled.length dataBits - mdl old.length dataBits = 0 ∧
    codingPrior scaled.length / codingPrior old.length = 1 ∧
    mdl unlimited.length dataBits - mdl old.length dataBits = 0 ∧
    codingPrior unlimited.length / codingPrior old.length = 1 := by
  have scaled := universal_saturated_law_zero_marginal_cost (fun _ => True) (fun _ => True)
    (Fin.val (n := n)) (Fin.val (n := k * n)) dataBits
  have unlimited := universal_saturated_law_zero_marginal_cost (fun _ => True) (fun _ => True)
    (Fin.val (n := n)) (id : ℕ → ℕ) dataBits
  exact ⟨scaled.2.2.2.2.1, scaled.2.2.2.2.2, unlimited.2.2.2.2⟩

private theorem prior_strictAnti : StrictAnti codingPrior := by
  intro i j hij
  simpa [codingPrior, one_div_pow] using
    (one_div_pow_lt_one_div_pow_of_lt (by norm_num : (1 : ℝ) < 2) hij)

private theorem kraft_width_mass {code : List (List Bool)} {k : ℕ}
    (h : ∀ w ∈ code, w.length ≤ k) :
    (code.length : ℝ) * codingPrior k ≤ (code.map (fun w => codingPrior w.length)).sum := by
  induction code with
  | nil => simp
  | cons w ws ih =>
    have hw := prior_strictAnti.antitone (h w (by simp))
    have hs := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    simp only [List.length_cons, Nat.cast_add, Nat.cast_one, List.map_cons, List.sum_cons]
    linarith

private theorem width_le_capacity {code : List (List Bool)} (hp : IsPrefixFree code) {k : ℕ}
    (h : ∀ w ∈ code, w.length ≤ k) : code.length ≤ 2 ^ k := by
  have hm := (kraft_width_mass h).trans (kraft_inequality hp)
  simp only [codingPrior, div_pow, one_pow, mul_one_div] at hm
  have bound := (div_le_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp hm
  exact_mod_cast (show (code.length : ℝ) ≤ (2 : ℝ) ^ k by linarith)

/-- Every finite prefix code has a word at least as long as the ceiling binary logarithm.
The nonempty hypothesis permits an actual witness, including the singleton empty-word code. -/
theorem finite_prefix_ceiling_witness {M : ℕ} (hM : 0 < M) (enc : Fin M → List Bool)
    (hp : IsPrefixFree (List.ofFn enc)) :
    ∃ i, Nat.clog 2 M ≤ (enc i).length := by
  obtain ⟨i, _, hi⟩ := (Finset.univ : Finset (Fin M)).exists_max_image
    (fun i => (enc i).length) ⟨⟨0, hM⟩, Finset.mem_univ _⟩
  refine ⟨i, (Nat.clog_le_iff_le_pow (by decide)).2 ?_⟩
  simpa using width_le_capacity hp (k := (enc i).length) (by
    intro w hw
    obtain ⟨j, rfl⟩ := List.mem_ofFn.mp hw
    exact hi j (Finset.mem_univ _))

theorem finite_cutoff_kraft_pigeonhole {M k : ℕ} (hk : 2 ^ k ≤ M)
    (enc : Fin M → List Bool) (hp : IsPrefixFree (List.ofFn enc)) :
    (∃ i, k ≤ (enc i).length) ∧ (∃ i, Nat.log 2 M ≤ (enc i).length) := by
  have hM : 0 < M := (Nat.two_pow_pos k).trans_le hk
  obtain ⟨i, hi⟩ := finite_prefix_ceiling_witness hM enc hp
  have budget := Nat.le_pow_clog (b := 2) (by decide) M
  have lift (t : ℕ) (ht : 2 ^ t ≤ M) : t ≤ Nat.clog 2 M :=
    (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp (ht.trans budget)
  exact ⟨⟨i, (lift k hk).trans hi⟩, ⟨i, (lift _ (Nat.pow_log_le_self _ hM.ne')).trans hi⟩⟩

/-- For any finite list of candidates, even a single *additional* codeword consumes positive
Kraft mass. Consequently the number with length at most k is strictly below the capacity. -/
private theorem strict_capacity_with_outsider {enc : ℕ → List Bool} (hp : PrefixIdentifies enc)
    (s : Finset ℕ) (k : ℕ) (short : ∀ i ∈ s, (enc i).length ≤ k) : s.card < 2 ^ k := by
  obtain ⟨j, hj⟩ := s.exists_notMem
  have hn : (j :: s.toList).Nodup := List.nodup_cons.mpr ⟨by simpa using hj, s.nodup_toList⟩
  have mass := kraft_inequality (sample_prefixFree hp hn)
  let words := s.toList.map enc
  have hlen : words.length = s.card := by simp [words]
  have low := kraft_width_mass (code := words) (k := k) (by
    intro w hw
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hw
    exact short i (by simpa using hi))
  change codingPrior (enc j).length + (words.map (fun w => codingPrior w.length)).sum ≤ 1 at mass
  have extra := codingPrior_pos (enc j).length
  have strict : (s.card : ℝ) * codingPrior k < 1 := by rw [hlen] at low; linarith
  simp only [codingPrior, div_pow, one_pow, mul_one_div] at strict
  have cut := (div_lt_iff₀ (by positivity : (0 : ℝ) < 2 ^ k)).mp strict
  exact_mod_cast (show (s.card : ℝ) < (2 : ℝ) ^ k by linarith)

/-- In a countably infinite code even lengths *equal* to the budget are exceptional.
There are at most 2^C - 1 such parameters. Every other cap costs more than C bits. -/
theorem arbitrary_cutoff_complexity_blowup {enc : ℕ → List Bool} (hp : PrefixIdentifies enc)
    (C : ℕ) : ∃ short : Finset ℕ, short.card ≤ 2 ^ C - 1 ∧
      ∀ i, i ∈ short ↔ (enc i).length ≤ C := by
  classical
  let small : Set ℕ := {i | (enc i).length ≤ C}
  have hf : small.Finite := by
    by_contra hi
    obtain ⟨s, hs, hcard⟩ := Set.Infinite.exists_subset_card_eq hi (2 ^ C)
    exact (strict_capacity_with_outsider hp s C (fun i h => hs h)).ne hcard
  have hbound := strict_capacity_with_outsider hp hf.toFinset C
    (fun _ h => hf.mem_toFinset.mp h)
  exact ⟨hf.toFinset, by omega, fun _ => hf.mem_toFinset⟩

/-- An infinite cutoff language cannot allocate the empty parameter to any threshold.
In the shared tagged language every cap therefore incurs a positive exact penalty and
leaves the next named bearer unrestored. -/
theorem finite_cutoff_strictly_more_complex_than_universal {enc : ℕ → List Bool}
    (hp : PrefixIdentifies enc) (cap : ℕ) (d : ℝ) :
    let finite := interpret (.cutoff cap) enc (fun _ : ℕ => True) id
    let universal := interpret .saturated enc (fun _ : ℕ => True) id
    mdl finite.1.length d - mdl universal.1.length d = (enc cap).length ∧
    codingPrior finite.1.length / codingPrior universal.1.length = codingPrior (enc cap).length ∧
    mdl universal.1.length d < mdl finite.1.length d ∧
    codingPrior finite.1.length < codingPrior universal.1.length ∧
    finite.2 cap cap ∧ (∀ y, ¬finite.2 (cap + 1) y) ∧ universal.2 (cap + 1) (cap + 1) := by
  have pos : 0 < (enc cap).length := by
    by_contra! h
    have empty : enc cap = [] := List.length_eq_zero_iff.mp (by omega)
    have pref : enc cap <+: enc (cap + 1) := by rw [empty]; exact List.nil_prefix
    have := hp pref
    omega
  dsimp [interpret, RestorationPolicy.word, w_univ, mdl]
  refine ⟨by push_cast; ring, ?_, by gcongr; exact_mod_cast (by omega : 1 < (enc cap).length + 1),
    prior_strictAnti (by omega), by simp,
    fun _ h => (Nat.not_succ_le_self cap) h.2.2, by simp⟩
  simp [codingPrior, pow_succ]

/-- Restricting to the short subcode gives the sharper finite bound 2^k for
lengths below k+1. A complete fixed-width code attains it. -/
theorem finite_short_cutoff_bound {M : ℕ} (enc : Fin M → List Bool)
    (hp : IsPrefixFree (List.ofFn enc)) (k : ℕ) :
    ((List.ofFn enc).filter (fun w => w.length < k + 1)).length ≤ 2 ^ k := by
  apply width_le_capacity (hp.sublist (List.filter_sublist ..))
  intro w hw
  simpa using (List.mem_filter.mp hw).2

/-- With exactly 2^K alternatives, a ceiling of K bits forces every word to
have length exactly K. This is the equality case of the worst-case bound. -/
theorem full_ceiling_forces_uniform_width (K : ℕ) (enc : Fin (2 ^ K) → List Bool)
    (hp : IsPrefixFree (List.ofFn enc)) (ceiling : ∀ i, (enc i).length ≤ K) :
    ∀ i, (enc i).length = K := by
  intro i
  apply (ceiling i).antisymm
  by_contra! shorter
  have strict : (∑ _j : Fin (2 ^ K), codingPrior K) < ∑ j, codingPrior (enc j).length :=
    Finset.sum_lt_sum (fun j _ => prior_strictAnti.antitone (ceiling j))
      ⟨i, Finset.mem_univ _, prior_strictAnti shorter⟩
  have mass : (∑ _j : Fin (2 ^ K), codingPrior K) = 1 := by
    simp [codingPrior]
  rw [mass] at strict
  exact strict.not_ge (indexed_kraft_inequality hp)

/-- Uniformly averaging over candidate caps costs at least log base two of their
number. Summing log x ≤ x - 1 at x = M times each coding mass handles slack
Kraft budgets as well as complete codebooks. -/
theorem finite_cutoff_mean_length_bound {M : ℕ} (hM : 0 < M) (enc : Fin M → List Bool)
    (hp : IsPrefixFree (List.ofFn enc)) :
    (∑ i, codingPrior (enc i).length) ≤ 1 ∧
    Real.logb 2 M ≤ (∑ i, ((enc i).length : ℝ)) / M := by
  have mpos : 0 < (M : ℝ) := by exact_mod_cast hM
  have two : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have kraft := indexed_kraft_inequality hp
  have point (i : Fin M) : Real.log M - (enc i).length * Real.log 2 ≤
      M * codingPrior (enc i).length - 1 := by
    have b := Real.log_le_sub_one_of_pos (mul_pos mpos (codingPrior_pos (enc i).length))
    rw [Real.log_mul mpos.ne' (codingPrior_pos _).ne'] at b
    simpa [codingPrior, Real.log_pow, Real.log_div] using b
  have total := Finset.sum_le_sum (s := Finset.univ) (fun i _ => point i)
  simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    nsmul_eq_mul, mul_one, ← Finset.sum_mul, ← Finset.mul_sum] at total
  have weight := mul_le_of_le_one_right mpos.le kraft
  refine ⟨kraft, ?_⟩
  rw [Real.logb, div_le_div_iff₀ two mpos]
  linarith

/-- Beyond a finite exceptional set even the parameter alone exceeds an arbitrary
reference budget. The comparison includes the policy tag and a named failure of coverage. -/
theorem cofinite_cap_dominance {enc : ℕ → List Bool} (hp : PrefixIdentifies enc)
    (C : ℕ) (d : ℝ) :
    ∃ exceptions : Finset ℕ, exceptions.card ≤ 2 ^ C - 1 ∧ ∀ cap ∉ exceptions,
      C < (enc cap).length ∧ mdl C d < mdl ((RestorationPolicy.cutoff cap).word enc).length d ∧
      codingPrior ((RestorationPolicy.cutoff cap).word enc).length < codingPrior C ∧
      ∀ y, ¬(interpret (.cutoff cap) enc (fun _ : ℕ => True) id).2 (cap + 1) y := by
  obtain ⟨s, hs, mem⟩ := arbitrary_cutoff_complexity_blowup hp C
  refine ⟨s, hs, fun cap h => ?_⟩
  have long : C < (enc cap).length := lt_of_not_ge (fun hle => h ((mem cap).2 hle))
  have full : C < ((RestorationPolicy.cutoff cap).word enc).length :=
    long.trans (Nat.lt_succ_self _)
  exact ⟨long, (add_lt_add_iff_right _).2 (Nat.cast_lt.mpr full), prior_strictAnti full,
    fun _ hrest => (Nat.not_succ_le_self cap) hrest.2.2⟩

/-- In a complete ceiling family every individual cap pays K payload bits. This applies
to a named threshold even when a shorter header-only reference budget is specified. -/
theorem full_ceiling_individual_cap (K C : ℕ) (h : C < K) (d : ℝ)
    (enc : Fin (2 ^ K) → List Bool) (hp : IsPrefixFree (List.ofFn enc))
    (ceiling : ∀ i, (enc i).length ≤ K) (cap : Fin (2 ^ K)) :
    mdl (true :: enc cap).length d - mdl C d = (K : ℝ) + 1 - C ∧
    codingPrior (true :: enc cap).length < codingPrior C ∧
    ∀ y, ¬(interpret (.cutoff cap.val) unaryCutoff (fun _ : ℕ => True) id).2 (cap.val + 1) y := by
  have width := full_ceiling_forces_uniform_width K enc hp ceiling cap
  simp only [List.length_cons, width, mdl, Nat.cast_add, Nat.cast_one]
  exact ⟨by ring, prior_strictAnti (by omega), fun _ hr => (Nat.not_succ_le_self _) hr.2.2⟩

/-! ## The eight-coordinate evidence lattice -/

set_option genSizeOfSpec false in
inductive SentienceCriterion where
  | hasNociceptors | hasIntegrativeBrain | hasNociceptorToBrainPathway | hasAnalgesicModulation
  | hasMotivationalTradeOff | hasFlexibleSelfProtection | hasAssociativeAvoidance | hasAnalgesicSelfAdmin
  deriving DecidableEq, Repr

/-- The powerset lattice on eight named Boolean coordinates. Join pools confirmed
findings, meet retains those common to both records, and order is inclusion. -/
abbrev SentienceEvidenceProfile := Finset SentienceCriterion

open SentienceCriterion

instance : Fintype SentienceCriterion where
  elems := {hasNociceptors, hasIntegrativeBrain, hasNociceptorToBrainPathway, hasAnalgesicModulation,
    hasMotivationalTradeOff, hasFlexibleSelfProtection, hasAssociativeAvoidance, hasAnalgesicSelfAdmin}
  complete c := by cases c <;> decide

set_option genSizeOfSpec false in
inductive SentienceTier where
  | peripheralNociceptionOnly | ambiguousGradedEvidence | centralizedValencedSentience
  deriving DecidableEq, Repr

def SentienceTier.rank : SentienceTier → ℕ
  | .peripheralNociceptionOnly => 0
  | .ambiguousGradedEvidence => 1
  | .centralizedValencedSentience => 2

instance : LinearOrder SentienceTier := LinearOrder.lift' SentienceTier.rank (by
  intro x y
  cases x <;> cases y <;> decide)

def neuralCore : SentienceEvidenceProfile :=
  {hasNociceptors, hasIntegrativeBrain, hasNociceptorToBrainPathway}

def tradeOffCertificate : SentienceEvidenceProfile := insert hasMotivationalTradeOff neuralCore
def protectionCertificate : SentienceEvidenceProfile := insert hasFlexibleSelfProtection neuralCore

/-- Either valence behavior can corroborate a connected central nociceptive system. -/
def CentralizedValencedSentience (p : SentienceEvidenceProfile) : Prop :=
  neuralCore ⊆ p ∧ (hasMotivationalTradeOff ∈ p ∨ hasFlexibleSelfProtection ∈ p)

instance (p : SentienceEvidenceProfile) : Decidable (CentralizedValencedSentience p) :=
  inferInstanceAs (Decidable (_ ∧ _))

def sentienceTier (p : SentienceEvidenceProfile) : SentienceTier :=
  if CentralizedValencedSentience p then .centralizedValencedSentience
  else if p ⊆ {hasNociceptors} then .peripheralNociceptionOnly else .ambiguousGradedEvidence

/-- Exact minimal certificates. Their intersection loses both behavioral findings,
so the accepted profiles form two principal upper sets with no single least profile. -/
theorem central_tier_minimal_certificates :
    (∀ p, sentienceTier p = .centralizedValencedSentience ↔
      tradeOffCertificate ⊆ p ∨ protectionCertificate ⊆ p) ∧
    ¬ tradeOffCertificate ⊆ protectionCertificate ∧ ¬ protectionCertificate ⊆ tradeOffCertificate ∧
    sentienceTier (tradeOffCertificate ∩ protectionCertificate) = .ambiguousGradedEvidence ∧
    ¬ ∃ m, ∀ p, sentienceTier p = .centralizedValencedSentience ↔ m ⊆ p := by
  have classify (p : SentienceEvidenceProfile) :
      sentienceTier p = .centralizedValencedSentience ↔
      tradeOffCertificate ⊆ p ∨ protectionCertificate ⊆ p := by
    simp only [sentienceTier, tradeOffCertificate,
      protectionCertificate, Finset.insert_subset_iff]
    split
    · rename_i h
      unfold CentralizedValencedSentience at h
      tauto
    · rename_i h
      unfold CentralizedValencedSentience at h
      split <;> simp only [reduceCtorEq] <;> tauto
  refine ⟨classify, by decide, by decide, by decide, ?_⟩
  rintro ⟨m, hm⟩
  have left := (hm _).mp ((classify _).mpr (.inl (Finset.Subset.refl _)))
  have right := (hm _).mp ((classify _).mpr (.inr (Finset.Subset.refl _)))
  have hall := (hm _).mpr (Finset.subset_inter left right)
  exact (by decide : sentienceTier (tradeOffCertificate ∩ protectionCertificate) ≠
    .centralizedValencedSentience) hall

theorem sentienceTier_monotone : Monotone sentienceTier := by
  intro p q hpq
  have up : CentralizedValencedSentience p → CentralizedValencedSentience q :=
    fun ⟨h, v⟩ => ⟨h.trans hpq, v.imp (fun hv => hpq hv) (fun hv => hpq hv)⟩
  have down : q ⊆ {hasNociceptors} → p ⊆ {hasNociceptors} := fun h => hpq.trans h
  unfold sentienceTier
  split_ifs <;> first | decide | solve_by_elim

theorem bare_nociception_never_triggers_valenced_sentience (p : SentienceEvidenceProfile)
    (bare : p ⊆ {hasNociceptors}) :
    sentienceTier p = .peripheralNociceptionOnly ∧ ¬ CentralizedValencedSentience p := by
  have noBrain : hasIntegrativeBrain ∉ p := fun h => (by decide :
    hasIntegrativeBrain ∉ ({hasNociceptors} : SentienceEvidenceProfile)) (bare h)
  have h : ¬ CentralizedValencedSentience p := fun v => noBrain (v.1 (by decide))
  exact ⟨by simp [sentienceTier, h, bare], h⟩

def spongeProfile : SentienceEvidenceProfile := ∅
def cnidarianProfile : SentienceEvidenceProfile := {hasNociceptors}
def insectPartialProfile : SentienceEvidenceProfile :=
  {hasNociceptors, hasIntegrativeBrain, hasAssociativeAvoidance}
def cephalopodProfile : SentienceEvidenceProfile :=
  insert hasAnalgesicSelfAdmin (insert hasAnalgesicModulation protectionCertificate)
def vertebrateProfile : SentienceEvidenceProfile := Finset.univ
def decapodProfile : SentienceEvidenceProfile := insert hasAssociativeAvoidance tradeOffCertificate

theorem taxonomic_profile_separation :
    sentienceTier spongeProfile = .peripheralNociceptionOnly ∧
    sentienceTier cnidarianProfile = .peripheralNociceptionOnly ∧
    sentienceTier insectPartialProfile = .ambiguousGradedEvidence ∧
    sentienceTier cephalopodProfile = .centralizedValencedSentience ∧
    sentienceTier vertebrateProfile = .centralizedValencedSentience ∧
    sentienceTier decapodProfile = .centralizedValencedSentience := by decide

/-! ## An architectural rule and arbitrary taxon lists -/

def criteriaOrder : List SentienceCriterion :=
  [hasNociceptors, hasIntegrativeBrain, hasNociceptorToBrainPathway, hasAnalgesicModulation,
   hasMotivationalTradeOff, hasFlexibleSelfProtection, hasAssociativeAvoidance, hasAnalgesicSelfAdmin]

def featureMask (p : SentienceEvidenceProfile) : List Bool :=
  criteriaOrder.map fun c => decide (c ∈ p)

def readMask (bits : List Bool) : SentienceEvidenceProfile :=
  ((criteriaOrder.zip bits).filterMap fun (c, b) => if b then some c else none).toFinset

/-- The false tag introduces two eight-bit sufficient masks. The true tag introduces
an S-bit bitmap in a fixed taxon order. Both alternatives pay for their tag. -/
def architectureWord : List Bool :=
  false :: (featureMask tradeOffCertificate ++ featureMask protectionCertificate)

def whitelistWord {S : ℕ} (listed : Fin S → Bool) : List Bool := true :: List.ofFn listed

/-- A common prefix language for the architectural description and every literal list. -/
def demarcationWord {S : ℕ} : Option (Fin S → Bool) → List Bool
  | none => architectureWord
  | some listed => whitelistWord listed

theorem demarcation_language_prefixIdentifies (S : ℕ) :
    PrefixIdentifies (demarcationWord (S := S)) := by
  intro a b h
  cases a <;> cases b
  · rfl
  · exact Bool.noConfusion (List.cons_prefix_cons.mp h).1
  · exact Bool.noConfusion (List.cons_prefix_cons.mp h).1
  · exact congrArg some (List.ofFn_injective ((List.cons_prefix_cons.mp h).2.eq_of_length (by simp)))

theorem architectural_predicate_decodes (p : SentienceEvidenceProfile) :
    architectureWord.length = 17 ∧
    (sentienceTier p = .centralizedValencedSentience ↔
      readMask (architectureWord.tail.take 8) ⊆ p ∨ readMask (architectureWord.tail.drop 8) ⊆ p) :=
  by
    rw [show readMask (architectureWord.tail.take 8) = tradeOffCertificate by decide,
      show readMask (architectureWord.tail.drop 8) = protectionCertificate by decide]
    exact ⟨rfl, central_tier_minimal_certificates.1 p⟩

/-- All literal bitmaps have exactly S payload bits. Any alternative prefix language
for all subsets also has a worst case of at least S bits, even before adding a tag. -/
theorem architectural_predicate_vs_species_whitelist (S : ℕ) (d : ℝ)
    (enc : (Fin S → Bool) → List Bool) (hp : PrefixIdentifies enc) :
    PrefixIdentifies (whitelistWord (S := S)) ∧
    (∀ listed : Fin S → Bool,
      (mdl architectureWord.length d < mdl (whitelistWord listed).length d ↔ 16 < S)) ∧
    ∃ listed, S ≤ (enc listed).length ∧ (architectureWord.length < S →
      mdl architectureWord.length d < mdl (enc listed).length d ∧
      codingPrior (enc listed).length < codingPrior architectureWord.length) := by
  classical
  let e := (Fintype.equivFinOfCardEq (show Fintype.card (Fin S → Bool) = 2 ^ S by simp)).symm
  let words := fun i => enc (e i)
  have hwords : IsPrefixFree (List.ofFn words) := by
    apply List.pairwise_ofFn.mpr
    intro i j hij
    exact ⟨fun h => hij.ne (e.injective (hp h)), fun h => hij.ne' (e.injective (hp h))⟩
  obtain ⟨i, hi⟩ := (finite_cutoff_kraft_pigeonhole (k := S) le_rfl words hwords).1
  refine ⟨?_, ?_, e i, hi, ?_⟩
  · intro a b h
    exact Option.some.inj (demarcation_language_prefixIdentifies S (i := some a) (j := some b) h)
  · intro listed
    simp only [mdl, add_lt_add_iff_right, Nat.cast_lt, whitelistWord, List.length_cons,
      List.length_ofFn, show architectureWord.length = 17 from rfl]
    omega
  · intro h
    have more := h.trans_le hi
    exact ⟨(add_lt_add_iff_right _).2 (Nat.cast_lt.mpr more), prior_strictAnti more⟩

/-! ## Chronological restriction of the Hinge 5 panel -/

section FilteredPanel

variable {Ω Site : Type*} [MeasurableSpace Ω] {firstHuman : ℕ}
    (panel : PainPanel Ω Site firstHuman) (profile : Site → SentienceEvidenceProfile)

def eligible (i : ℕ) : Prop :=
  sentienceTier (profile (panel.window i).site) = .centralizedValencedSentience

instance (i : ℕ) : Decidable (eligible panel profile i) :=
  inferInstanceAs (Decidable (_ = _))

/-- Compress the eligible windows in their original order. An exhausted finite stream
has no source index. In particular, no rejected observation fills out a finite panel. -/
noncomputable def sourceIndex (j : ℕ) : Option ℕ := by
  classical
  let p := eligible panel profile
  exact if ∀ hf : (Set.ofPred p).Finite, j < hf.toFinset.card then some (Nat.nth p j) else none

theorem sourceIndex_exact (j i : ℕ) :
    sourceIndex panel profile j = some i ↔
    eligible panel profile i ∧ Nat.count (eligible panel profile) i = j := by
  classical
  unfold sourceIndex
  dsimp only
  split_ifs with h
  · simp only [Option.some.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.nth_mem _ h, Nat.count_nth h⟩
    · rintro ⟨hi, rfl⟩
      exact Nat.nth_count hi
  · constructor
    · simp
    · rintro ⟨hi, rfl⟩
      exact (h (fun hf => Nat.count_lt_card hf hi)).elim

/-- Retained windows keep their full dating and observations. After exhaustion the
neutral event at the empty site contributes no data to any subsequent history. -/
noncomputable def filteredPainPanel : PainPanel Ω (Option Site) firstHuman where
  window j :=
    let idx := sourceIndex panel profile j
    let w := panel.window (idx.getD 0)
    ⟨idx.map (fun i => (panel.window i).site), w.protectiveEnd, w.extraPeriods, w.prehuman⟩
  incapacitatingPain
    | some s, date => panel.incapacitatingPain s date
    | none, _ => ⟨Set.univ, MeasurableSet.univ⟩

theorem filtered_episode_at_source {j i : ℕ} (h : sourceIndex panel profile j = some i) :
    ((filteredPainPanel panel profile).episode j).event = (panel.episode i).event := by
  let w := panel.window i
  let lifted : PainWindow (Option Site) firstHuman :=
    ⟨some w.site, w.protectiveEnd, w.extraPeriods, w.prehuman⟩
  have window_eq : (filteredPainPanel panel profile).window j = lifted := by
    simp [filteredPainPanel, h, lifted, w]
  let readWindow (v : PainWindow (Option Site) firstHuman) : Set Ω :=
    ⋂ t : Fin (v.extraPeriods + 2), ((filteredPainPanel panel profile).incapacitatingPain
      v.site (v.protectiveEnd + 1 + t.val)).event
  exact congrArg readWindow window_eq

theorem exhausted_episode_is_neutral {j : ℕ} (h : sourceIndex panel profile j = none) :
    ((filteredPainPanel panel profile).episode j).event = Set.univ := by
  simp [PainPanel.episode, filteredPainPanel, h]

/-- For every original horizon the compressed history is exactly the intersection of
its eligible observations. The exponent on a selective cap thus counts eligible windows. -/
theorem filtered_history_exact (n : ℕ) (ω : Ω) :
    ω ∈ (filteredPainPanel panel profile).history (Nat.count (eligible panel profile) n) ↔
      ∀ i < n, eligible panel profile i → ω ∈ (panel.episode i).event := by
  rw [PainPanel.history, mem_prefixEvent]
  let p := eligible panel profile
  constructor
  · intro h i hi hel
    have src := (sourceIndex_exact panel profile (Nat.count p i) i).2 ⟨hel, rfl⟩
    rw [← filtered_episode_at_source panel profile src]
    exact h _ (Nat.count_strict_mono hel hi)
  · intro h j hj
    have valid (hf : (Set.ofPred p).Finite) : j < hf.toFinset.card :=
      hj.trans_le (Nat.count_le_card hf n)
    have hel := Nat.nth_mem j valid
    have src := (sourceIndex_exact panel profile j (Nat.nth p j)).2 ⟨hel, Nat.count_nth valid⟩
    rw [filtered_episode_at_source panel profile src]
    exact h _ (Nat.nth_lt_of_lt_count hj) hel

/-- All five Hinge 5 laws on the restricted records, with their original probability
and support hypotheses. Filtering changes which event receives a likelihood ratio. -/
theorem filtered_sentient_painPanel_preserves_hinge5_reserve_laws
    {β : Type*} [MeasurableSpace β] (design biology : Measure Ω)
    [IsProbabilityMeasure design] [IsProbabilityMeasure biology] (w : unitInterval)
    (laterD laterB : Kernel Ω β) [IsMarkovKernel laterD] [IsMarkovKernel laterB] :
    let q := filteredPainPanel panel profile
    (∀ j i, sourceIndex panel profile j = some i →
      sentienceTier (profile (panel.window i).site) = .centralizedValencedSentience) ∧
    (∀ n (c : ℝ), 0 ≤ c → ∀ rival : 0 < biology.real (q.history n),
      (∀ i < n, 0 < design.real (q.history i) →
        stepRatio design biology (q.history i) (q.episode i).event ≤ c) →
      likelihoodRatio design biology (q.history n) rival ≤ c ^ n) ∧
    (∀ n (rival : 0 < biology.real (q.history n)),
      likelihoodRatio (reservedForecast biology design w) biology (q.history n) rival =
        (w : ℝ) + (1 - (w : ℝ)) * likelihoodRatio design biology (q.history n) rival) ∧
    (∀ n (rival : 0 < biology.real (q.history n)), (w : ℝ) ≤
      likelihoodRatio (reservedForecast biology design w) biology (q.history n) rival) ∧
    (0 < (w : ℝ) → ∀ rival : ∀ n, 0 < biology.real (q.history n),
      ¬ Tendsto (fun n => likelihoodRatio (reservedForecast biology design w) biology
        (q.history n) (rival n)) atTop (nhds 0)) ∧
    (∀ n (rival : 0 < biology.real (q.history n)),
      (design ⊗ₘ laterD).real (Prod.fst ⁻¹' q.history n) /
        (biology ⊗ₘ laterB).real (Prod.fst ⁻¹' q.history n) =
      likelihoodRatio design biology (q.history n) rival) := by
  let q := filteredPainPanel panel profile
  exact ⟨fun j i h => ((sourceIndex_exact panel profile j i).mp h).1,
    fun _ _ hc rival cap => q.selective_prevention_bound design biology hc rival cap,
    fun n => reserved_weight_ratio biology design w (q.history n),
    fun n => reserved_weight_floor biology design w (q.history n),
    fun hw => reserved_weight_blocks_collapse biology design w hw q.history,
    later_restoration_preserves_pain_ratio q design biology laterD laterB⟩

/-- A filtered event identifies the reserve weight precisely when its two component
forecasts differ. Equal component likelihoods erase all information about the weight. -/
theorem filtered_reserve_identifiability_iff (biology other : Measure Ω)
    [IsProbabilityMeasure biology] [IsProbabilityMeasure other] (n : ℕ)
    (supported : 0 < biology.real ((filteredPainPanel panel profile).history n))
    (u v : unitInterval) :
    let e := (filteredPainPanel panel profile).history n
    likelihoodRatio (reservedForecast biology other u) biology e supported =
      likelihoodRatio (reservedForecast biology other v) biology e supported ↔
    u = v ∨ other.real e = biology.real e := by
  dsimp only
  rw [reserved_weight_ratio, reserved_weight_ratio]
  let e := (filteredPainPanel panel profile).history n
  let r := likelihoodRatio other biology e supported
  have same : r = 1 ↔ other.real e = biology.real e := div_eq_one_iff_eq supported.ne'
  change (u : ℝ) + (1 - (u : ℝ)) * r = (v : ℝ) + (1 - (v : ℝ)) * r ↔ _
  constructor
  · intro h
    have eq : ((u : ℝ) - (v : ℝ)) * (1 - r) = 0 := by linarith
    rcases mul_eq_zero.mp eq with a | b
    · exact .inl (Subtype.ext (sub_eq_zero.mp a))
    · exact .inr (same.mp (by linarith))
  · rintro (rfl | eq)
    · rfl
    · rw [same.mpr eq]; ring

end FilteredPanel

def matchedProfile (i : ℕ) : SentienceEvidenceProfile :=
  if i = 0 then vertebrateProfile else cnidarianProfile

private theorem matched_eligible (i : ℕ) : eligible MatchedPair.panel matchedProfile i ↔ i = 0 := by
  change sentienceTier (if i = 0 then vertebrateProfile else cnidarianProfile) = _ ↔ _
  split_ifs <;> simp_all [taxonomic_profile_separation.2.1,
    taxonomic_profile_separation.2.2.2.2.1]

/-- A mixed panel on the actual Hinge 5 matched-pair model. Site zero is retained,
site one is dropped, and world one passes the filtered history but fails the raw history. -/
theorem mixed_panel_strict_elimination :
    let profile := matchedProfile
    let q := filteredPainPanel MatchedPair.panel profile
    sourceIndex MatchedPair.panel profile 0 = some 0 ∧
    (∀ j, sourceIndex MatchedPair.panel profile j ≠ some 1) ∧
    1 ∈ q.history (Nat.count (eligible MatchedPair.panel profile) 2) ∧
    1 ∉ MatchedPair.panel.history 2 := by
  let profile := matchedProfile
  have hel := matched_eligible
  have obs (i : ℕ) : 1 ∈ (MatchedPair.panel.episode i).event ↔ i < 1 := by
    change 1 ∈ ⋂ j : Fin 2, {m : ℕ | 0 + 1 + j.val = 0 ∨ i < m} ↔ _
    simp
  refine ⟨(sourceIndex_exact _ profile 0 0).2 ⟨(hel 0).2 rfl, by simp⟩,
    fun j h => (by decide : (1 : ℕ) ≠ 0) ((hel 1).1 (((sourceIndex_exact _ profile j 1).1 h).1)),
    (filtered_history_exact _ profile 2 1).2 ?_, ?_⟩
  · intro i _ hi
    exact (obs i).2 (by rw [(hel i).1 hi]; decide)
  · intro h
    exact (Nat.lt_irrefl 1) ((obs 1).1 ((mem_prefixEvent _ 2 1).1 h 1 (by decide)))

/-- In the eight-exposure experiment the restricted Bayes factor is two thirds at
every positive original horizon. Including the rejected second window gives one quarter. -/
theorem matched_pair_filtered_bayes_factors (n : ℕ) (hn : 0 < n) :
    let q := filteredPainPanel MatchedPair.panel matchedProfile
    let d := MatchedPair.forecast MatchedPair.postPreventionCount
    let b := MatchedPair.forecast MatchedPair.functionOnlyCount
    let record := q.history (Nat.count (eligible MatchedPair.panel matchedProfile) n)
    record = MatchedPair.panel.history 1 ∧
    d.real record / b.real record = 2 / 3 ∧
    d.real (MatchedPair.panel.history 2) / b.real (MatchedPair.panel.history 2) = 1 / 4 := by
  have same : (filteredPainPanel MatchedPair.panel matchedProfile).history
      (Nat.count (eligible MatchedPair.panel matchedProfile) n) = MatchedPair.panel.history 1 := by
    ext ω
    rw [filtered_history_exact, PainPanel.history, mem_prefixEvent]
    constructor
    · intro h i hi
      have hz : i = 0 := by omega
      exact h i (hz ▸ hn) ((matched_eligible i).2 hz)
    · intro h i _ hi
      exact h i (by rw [(matched_eligible i).1 hi]; decide)
  exact ⟨same, same ▸ MatchedPair.dependent_second_site.1, MatchedPair.dependent_second_site.2.1⟩

/-- A named eligible bearer past every cap in a mixed countable population. The
same architectural test supplies the antecedent of the restoration law on both rosters. -/
theorem eligible_bearer_past_every_cap (cap : ℕ) :
    let s := fun x : ℕ => CentralizedValencedSentience (if x = 0 then spongeProfile else decapodProfile)
    let A := interpret .saturated unaryCutoff s id
    let B := interpret (.cutoff cap) unaryCutoff s id
    ¬ s 0 ∧ s (cap + 1) ∧ A.2 (cap + 1) (cap + 1) ∧
    (∀ y, ¬ B.2 (cap + 1) y) ∧ (∀ y, A.2 (cap + 1) y → y = cap + 1) := by
  have yes : CentralizedValencedSentience decapodProfile := by decide
  have no : ¬ CentralizedValencedSentience spongeProfile := by decide
  simp [interpret, yes, no]

open DDF.UnifiedReality.MetaphysicsAndTheology.SingleCarrierAttributeLadderAndHingeExtensions
  (ValidFiniteProbLaw h5_mixture_feasibility_iff)

/-- Probability of the observed eligibility bit in a three-cell archive. -/
def evidenceMarginal (profile : Fin 3 → SentienceEvidenceProfile) (law : Fin 3 → ℚ)
    (retained : Bool) : ℚ :=
  ∑ i, if decide (CentralizedValencedSentience (profile i)) = retained then law i else 0

/-- A sharp loss of identifiability on the single-carrier mixture model. The raw
three-cell forecast permits only weight zero. Publishing the architectural decision
alone gives the same nonconstant binary observation (half of each outcome) at every weight. -/
theorem coarsening_can_erase_the_entire_reserve_constraint (w : ℚ) (hw : 0 ≤ w) (hw' : w ≤ 1) :
    let P : Fin 3 → ℚ := ![1 / 2, 0, 1 / 2]
    let L : Fin 3 → ℚ := ![1 / 2, 1 / 4, 1 / 4]
    let profiles : Fin 3 → SentienceEvidenceProfile := ![vertebrateProfile, cnidarianProfile, spongeProfile]
    ((∃ R, ValidFiniteProbLaw R ∧ ∀ i, P i = w * L i + (1 - w) * R i) ↔ w = 0) ∧
    (∀ b, evidenceMarginal profiles P b = 1 / 2 ∧ evidenceMarginal profiles L b = 1 / 2) ∧
    ∃ R : Bool → ℚ, (∀ b, 0 ≤ R b) ∧ R false + R true = 1 ∧
      ∀ b, evidenceMarginal profiles P b = w * evidenceMarginal profiles L b + (1 - w) * R b := by
  intro P L profiles
  have hP : ValidFiniteProbLaw P := ⟨by decide +kernel, by decide +kernel⟩
  have hL : ValidFiniteProbLaw L := ⟨by decide +kernel, by decide +kernel⟩
  have marginal : ∀ b, evidenceMarginal profiles P b = 1 / 2 ∧
      evidenceMarginal profiles L b = 1 / 2 := by decide +kernel
  refine ⟨⟨?_, ?_⟩, marginal, fun _ => 1 / 2, fun _ => by norm_num, by norm_num, ?_⟩
  · intro mix
    rcases hw'.lt_or_eq with lt | rfl
    · have h := (h5_mixture_feasibility_iff P L w lt hP.2 hL.2).1 mix 1
      change w * (1 / 4) ≤ 0 at h
      linarith
    · obtain ⟨R, _, h⟩ := mix
      have bad := h 1
      change (0 : ℚ) = 1 * (1 / 4) + (1 - 1) * R 1 at bad
      norm_num at bad
  · rintro rfl
    exact ⟨P, hP, fun _ => by ring⟩
  · intro b
    rw [(marginal b).1, (marginal b).2]
    ring

/-! ## Constraint transfers and kernel verification -/

def infiniteSustainerSentienceTransfers : List ConstraintTransfer :=
  [ ConstraintTransfer.ofNames "XFER.W20ISL.CAPACITY" .informationalQuantumSubstrate .r8_moralObligation
      ``kraft_inequality ``arbitrary_cutoff_complexity_blowup .forbids
      ["An unlimited family of uniformly short recoverable cutoff parameters"]
      "Every omitted threshold consumes positive Kraft mass." "Which thresholds receive short words."
      "Binary prefix descriptions of all natural-number cutoffs."
  , ConstraintTransfer.ofNames "XFER.W20ISL.PRICE" .informationalQuantumSubstrate .layer0Ground
      ``indexed_kraft_inequality ``full_ceiling_forces_uniform_width .prices
      ["A discount for one threshold in a complete family at the optimal ceiling"]
      "Every threshold fills the ceiling exactly." "The choice of model language."
      "Two to the K distinct thresholds with a K-bit ceiling."
  , ConstraintTransfer.ofNames "XFER.W20ISL.PANEL" .r6_organismicGoal .r7_consciousWelfare
      ``PainPanel.selective_prevention_bound ``filtered_sentient_painPanel_preserves_hinge5_reserve_laws
      .shapes ["Counting a peripheral-only window as a retained pain episode"]
      "The likelihood laws apply to the compressed sequence." "Empirical assignment of each profile."
      "Pre-human windows selected by the architectural evidence rule."
  , ConstraintTransfer.ofNames "XFER.W20ISL.RESERVE" .r7_consciousWelfare .layer0Ground
      ``reserved_weight_ratio ``filtered_reserve_identifiability_iff .leavesOpen
      ["Identifying the reserve from a retained event of equal component probability"]
      "A difference in event mass makes the weight identifiable." "The weight when both masses agree."
      "Supported filtered events under fixed component forecasts."
  , ConstraintTransfer.ofNames "XFER.W20ISL.MATCHED" .r2_causalRole .r7_consciousWelfare
      ``MatchedPair.dependent_second_site ``matched_pair_filtered_bayes_factors .shapes
      ["Reusing the two-site likelihood ratio after the second site is excluded"]
      "The retained site gives two thirds." "The composition of other panels."
      "The eight-exposure Hinge 5 matched-pair forecast." ]

theorem infiniteSustainerSentienceTransfers_verified :
    ConstraintTransfer.CatalogOk "XFER.W20ISL." 5 infiniteSustainerSentienceTransfers :=
  ConstraintTransfer.catalogOk_of_bool (by decide +kernel)

/-- A universe-closed interface to all results. The carrier-parametric theorems above
remain available at arbitrary universes. -/
theorem infinite_sustainer_and_sentience_lattice_master :
    (type_of% @unaryCutoff_prefixIdentifies) ∧
    (type_of% @restoration_language_prefixIdentifies) ∧
    (type_of% @universal_saturated_law_zero_marginal_cost.{0,0}) ∧
    (type_of% @finite_scaling_and_countable_extension) ∧
    (type_of% @finite_prefix_ceiling_witness) ∧
    (type_of% @finite_cutoff_kraft_pigeonhole) ∧
    (type_of% @arbitrary_cutoff_complexity_blowup) ∧
    (type_of% @finite_cutoff_strictly_more_complex_than_universal) ∧
    (type_of% @finite_short_cutoff_bound) ∧
    (type_of% @full_ceiling_forces_uniform_width) ∧
    (type_of% @finite_cutoff_mean_length_bound) ∧
    (type_of% @cofinite_cap_dominance) ∧
    (type_of% @full_ceiling_individual_cap) ∧
    (type_of% @central_tier_minimal_certificates) ∧
    (type_of% @sentienceTier_monotone) ∧
    (type_of% @bare_nociception_never_triggers_valenced_sentience) ∧
    (type_of% @taxonomic_profile_separation) ∧
    (type_of% @demarcation_language_prefixIdentifies) ∧
    (type_of% @architectural_predicate_decodes) ∧
    (type_of% @architectural_predicate_vs_species_whitelist) ∧
    (type_of% @sourceIndex_exact.{0,0}) ∧
    (type_of% @filtered_episode_at_source.{0,0}) ∧
    (type_of% @exhausted_episode_is_neutral.{0,0}) ∧
    (type_of% @filtered_history_exact.{0,0}) ∧
    (type_of% @filtered_sentient_painPanel_preserves_hinge5_reserve_laws.{0,0,0}) ∧
    (type_of% @filtered_reserve_identifiability_iff.{0,0}) ∧
    (type_of% @mixed_panel_strict_elimination) ∧
    (type_of% @matched_pair_filtered_bayes_factors) ∧
    (type_of% @eligible_bearer_past_every_cap) ∧
    (type_of% @coarsening_can_erase_the_entire_reserve_constraint) ∧
    (type_of% @infiniteSustainerSentienceTransfers_verified) ∧
    (type_of% @SentienceCriterion.ofNat_ctorIdx) ∧ (type_of% @SentienceTier.ofNat_ctorIdx) ∧
    (type_of% @RestorationPolicy.cutoff.inj) ∧ (type_of% @RestorationPolicy.cutoff.injEq) ∧
    (type_of% @PainWindow.mk.congr_simp.{0}) ∧
    (type_of% @DDF.Hinges.EvidentialHorrorAndHiddennessHinge.Observation.mk.congr_simp.{0}) :=
  ⟨@unaryCutoff_prefixIdentifies,
   @restoration_language_prefixIdentifies,
   @universal_saturated_law_zero_marginal_cost.{0,0},
   @finite_scaling_and_countable_extension,
   @finite_prefix_ceiling_witness,
   @finite_cutoff_kraft_pigeonhole,
   @arbitrary_cutoff_complexity_blowup,
   @finite_cutoff_strictly_more_complex_than_universal,
   @finite_short_cutoff_bound,
   @full_ceiling_forces_uniform_width,
   @finite_cutoff_mean_length_bound,
   @cofinite_cap_dominance,
   @full_ceiling_individual_cap,
   @central_tier_minimal_certificates,
   @sentienceTier_monotone,
   @bare_nociception_never_triggers_valenced_sentience,
   @taxonomic_profile_separation,
   @demarcation_language_prefixIdentifies,
   @architectural_predicate_decodes,
   @architectural_predicate_vs_species_whitelist,
   @sourceIndex_exact.{0,0},
   @filtered_episode_at_source.{0,0},
   @exhausted_episode_is_neutral.{0,0},
   @filtered_history_exact.{0,0},
   @filtered_sentient_painPanel_preserves_hinge5_reserve_laws.{0,0,0},
   @filtered_reserve_identifiability_iff.{0,0},
   @mixed_panel_strict_elimination,
   @matched_pair_filtered_bayes_factors,
   @eligible_bearer_past_every_cap,
   @coarsening_can_erase_the_entire_reserve_constraint,
   @infiniteSustainerSentienceTransfers_verified,
   @SentienceCriterion.ofNat_ctorIdx, @SentienceTier.ofNat_ctorIdx,
   @RestorationPolicy.cutoff.inj, @RestorationPolicy.cutoff.injEq,
   @PainWindow.mk.congr_simp.{0}, @DDF.Hinges.EvidentialHorrorAndHiddennessHinge.Observation.mk.congr_simp.{0}⟩

open DDF.Meta.KernelHygieneAndVacuityAudit in
#ddf_audit_frontier_module {
  label := "Infinite Sustainer and Sentience Lattice"
  master := some ``infinite_sustainer_and_sentience_lattice_master
  masterWitness := some ``mixed_panel_strict_elimination
  requireMasterWitness := true
  requireMasterCoversPublic := true
  auditPrivateTheorems := true
  bridgeIdPrefix := "XFER.W20ISL."
  expectedTransferCount := some 5
  requireAllFourKinds := true
  requireUniqueTargets := true
  reachabilityMode := .transitiveLocalThmPruned
  extraCouplings := [(``h5_mixture_feasibility_iff, ``coarsening_can_erase_the_entire_reserve_constraint)]
  transfers := AuditTransfer.ofList infiniteSustainerSentienceTransfers
}

#print axioms infinite_sustainer_and_sentience_lattice_master

end DDF.UnifiedReality.MetaphysicsAndTheology.InfiniteSustainerAndSentienceLattice
