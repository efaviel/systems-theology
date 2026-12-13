import DDF.Foundations.CoalitionRigidity
import DDF.Foundations.ProbabilityAndBayesianInference
import DDF.Reality.InstitutionsPowerAndAccountability
import Mathlib

/-!
# Byzantine witnesses and quorum certificates

All signatures concern a single decision instance. A certificate counts distinct
committee members. Honest members may abstain, but each signs at most one verdict.
The exact threshold for a guaranteed honest overlap is `n + f < 2 * q`, as proved
in `sharp_quorum_threshold`. Availability means that the remaining members
can reach the threshold even if every faulty member withholds its signature.

The countermodels finalize on receipt of a local certificate. Two observers first
receive different certificates, then receive the complete set of signatures.
Finality preserves their initial decisions even after communication recovers.
-/

namespace DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum

variable {ι V : Type*}

/-- A finite electorate with a fixed set of members permitted to equivocate. -/
structure Committee (ι : Type*) where
  members : Finset ι
  faulty : Finset ι
  faulty_subset : faulty ⊆ members

namespace Committee

variable (C : Committee ι)

def WithinBudget (f : ℕ) : Prop := C.faulty.card ≤ f

def IsQuorum (q : ℕ) (Q : Finset ι) : Prop := Q ⊆ C.members ∧ q ≤ Q.card

/-- A signing history records all signatures issued for this instance. -/
def HonestSigning (signs : ι → V → Prop) : Prop :=
  ∀ i ∈ C.members, i ∉ C.faulty → ∀ a b, signs i a → signs i b → a = b

def Certified (q : ℕ) (signs : ι → V → Prop) (v : V) : Prop :=
  ∃ Q, C.IsQuorum q Q ∧ ∀ i ∈ Q, signs i v

variable [DecidableEq ι] {C : Committee ι} {q f : ℕ} {L R : Finset ι}

/-- Inclusion-exclusion also applies to certificates with unequal thresholds. -/
theorem intersection_lower_bound {a b : ℕ}
    (hL : C.IsQuorum a L) (hR : C.IsQuorum b R) :
    a + b - C.members.card ≤ (L ∩ R).card :=
  DDF.Foundations.CoalitionRigidity.card_inter_ge_of_subset_card_ge hL.1 hR.1 hL.2 hR.2

/-- Removing every possible equivocator still leaves this many common signers. -/
theorem honest_intersection_lower_bound {a b : ℕ} (hf : C.WithinBudget f)
    (hL : C.IsQuorum a L) (hR : C.IsQuorum b R) :
    a + b - (C.members.card + f) ≤ ((L ∩ R) \ C.faulty).card := by
  rw [← Nat.sub_sub]
  calc
    a + b - C.members.card - f ≤ (L ∩ R).card - f :=
      Nat.sub_le_sub_right (intersection_lower_bound hL hR) f
    _ ≤ (L ∩ R).card - C.faulty.card := Nat.sub_le_sub_left hf _
    _ ≤ _ := Finset.le_card_sdiff C.faulty (L ∩ R)

/-- Under the strict threshold the overlap exceeds the entire fault budget. -/
theorem quorum_intersection_safety (hs : C.members.card + f < 2 * q)
    (hL : C.IsQuorum q L) (hR : C.IsQuorum q R) :
    f + 1 ≤ (L ∩ R).card := by
  have hi := intersection_lower_bound hL hR
  omega

private theorem pair_quorums_overlap (hs : C.members.card + f < 2 * q)
    (hL : C.IsQuorum q L) (hR : C.IsQuorum q R) :
    DDF.Foundations.CoalitionRigidity.PairwiseOverlap ({L, R} : Finset (Finset ι)) (f + 1) := by
  intro A hA B hB
  simp only [Finset.mem_insert, Finset.mem_singleton] at hA hB
  rcases hA with rfl | rfl <;> rcases hB with rfl | rfl
  · exact quorum_intersection_safety hs hL hL
  · exact quorum_intersection_safety hs hL hR
  · exact quorum_intersection_safety hs hR hL
  · exact quorum_intersection_safety hs hR hR

theorem exists_honest_common_signer (hf : C.WithinBudget f)
    (hs : C.members.card + f < 2 * q) (hL : C.IsQuorum q L) (hR : C.IsQuorum q R) :
    ∃ i, i ∈ L ∧ i ∈ R ∧ i ∉ C.faulty := by
  obtain ⟨i, hi, hgood⟩ := DDF.Foundations.CoalitionRigidity.quorum_overlap_honest_witness
    (A := L) (B := R) (pair_quorums_overlap hs hL hR) hf (by simp) (by simp)
  obtain ⟨hiL, hiR⟩ := Finset.mem_inter.mp hi
  exact ⟨i, hiL, hiR, hgood⟩

/-- At the standard committee size, any threshold of at least two thirds rounded up
gives at least one more common signer than the maximum number of faulty signers. -/
theorem standard_quorum_intersection (hn : C.members.card = 3 * f + 1)
    (hq : 2 * f + 1 ≤ q) (hL : C.IsQuorum q L) (hR : C.IsQuorum q R) :
    f + 1 ≤ (L ∩ R).card :=
  quorum_intersection_safety (by omega) hL hR

/-- For larger committees the threshold can instead scale with membership. -/
theorem quorum_intersection_of_n_sub_f (hn : 3 * f + 1 ≤ C.members.card)
    (hq : C.members.card - f ≤ q) (hL : C.IsQuorum q L) (hR : C.IsQuorum q R) :
    f + 1 ≤ (L ∩ R).card :=
  quorum_intersection_safety (by omega) hL hR

/-- An honest common signer equates the two certified verdicts. -/
theorem certified_agreement {signs : ι → V → Prop} {a b : V}
    (hf : C.WithinBudget f) (hs : C.members.card + f < 2 * q)
    (honest : C.HonestSigning signs) (ha : C.Certified q signs a)
    (hb : C.Certified q signs b) : a = b := by
  obtain ⟨QA, hA, signedA⟩ := ha
  obtain ⟨QB, hB, signedB⟩ := hb
  exact DDF.Foundations.CoalitionRigidity.quorum_certified_agreement_on
    (M := C.members) (Q := ({QA, QB} : Finset (Finset ι))) (A := QA) (B := QB)
    (fun X hX => by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hX
      rcases hX with rfl | rfl
      · exact hA.1
      · exact hB.1)
    (pair_quorums_overlap hs hA hB) hf honest (by simp) (by simp) signedA signedB

/-- The honest members alone form a quorum if all faulty members withhold. -/
theorem quorum_despite_withholding (hf : C.WithinBudget f) (hq : q ≤ C.members.card - f) :
    C.IsQuorum q (C.members \ C.faulty) := by
  refine ⟨Finset.sdiff_subset, ?_⟩
  rw [Finset.card_sdiff_of_subset C.faulty_subset]
  unfold WithinBudget at hf
  omega

end Committee

/-- Exactly above three times the budget a threshold satisfies both requirements. -/
theorem safe_available_threshold_iff (n f : ℕ) :
    (∃ q, n + f < 2 * q ∧ q ≤ n - f) ↔ 3 * f < n :=
  (exists_congr fun _ => and_comm).trans
    (DDF.Foundations.CoalitionRigidity.sharp_bft_threshold_iff n f)

/-- Concrete tight quorums are the first and the last k witnesses on a roster. -/
def leftBlock (k : ℕ) : Finset ℕ := Finset.range k

def rightBlock (n k : ℕ) : Finset ℕ := Finset.Ico (n - k) n

def intervalCommittee (n k : ℕ) : Committee ℕ where
  members := Finset.range n
  faulty := leftBlock k ∩ rightBlock n k
  faulty_subset := by
    intro i hi
    exact Finset.mem_range.mpr (Finset.mem_Ico.mp (Finset.mem_inter.mp hi).2).2

theorem block_quorums {n k q : ℕ} (hk : k ≤ n) (hq : q ≤ k) :
    (intervalCommittee n k).IsQuorum q (leftBlock k) ∧
    (intervalCommittee n k).IsQuorum q (rightBlock n k) := by
  constructor
  · refine ⟨?_, by simpa [leftBlock] using hq⟩
    intro i hi
    exact Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_range.mp hi) hk)
  · refine ⟨?_, ?_⟩
    · intro i hi
      exact Finset.mem_range.mpr (Finset.mem_Ico.mp hi).2
    · simp only [rightBlock, Nat.card_Ico]
      omega

theorem block_intersection {n k : ℕ} (hk : k ≤ n) :
    leftBlock k ∩ rightBlock n k = Finset.Ico (n - k) k := by
  ext i
  simp only [leftBlock, rightBlock, Finset.mem_inter, Finset.mem_range, Finset.mem_Ico]
  omega

theorem block_fault_count {n k : ℕ} (hk : k ≤ n) :
    (intervalCommittee n k).faulty.card = 2 * k - n := by
  change (leftBlock k ∩ rightBlock n k).card = _
  rw [block_intersection hk, Nat.card_Ico]
  omega

/-- Each block signs its own verdict. Exactly the common signers equivocate. -/
def blockSigns (L R : Finset ι) (i : ι) : Bool → Prop
  | false => i ∈ L
  | true => i ∈ R

theorem block_signing_honest [DecidableEq ι] {C : Committee ι} {L R : Finset ι}
    (hcover : L ∩ R ⊆ C.faulty) : C.HonestSigning (blockSigns L R) := by
  intro i _ hgood a b ha hb
  cases a <;> cases b
  · rfl
  · exact (hgood (hcover (Finset.mem_inter.mpr ⟨ha, hb⟩))).elim
  · exact (hgood (hcover (Finset.mem_inter.mpr ⟨hb, ha⟩))).elim
  · rfl

theorem block_certificates {C : Committee ι} {q : ℕ} {L R : Finset ι}
    (hL : C.IsQuorum q L) (hR : C.IsQuorum q R) :
    C.Certified q (blockSigns L R) false ∧ C.Certified q (blockSigns L R) true :=
  ⟨⟨L, hL, fun _ hi => hi⟩, ⟨R, hR, fun _ hi => hi⟩⟩

/-- Test binary agreement against every allowed fault placement and signing history
on an n-member roster of natural-number identities. -/
def UniversalAgreement (n f q : ℕ) : Prop :=
  ∀ C : Committee ℕ, C.members.card = n → C.WithinBudget f →
    ∀ signs : ℕ → Bool → Prop, C.HonestSigning signs →
      C.Certified q signs false → C.Certified q signs true → False

/-- For an attainable threshold the counting condition is necessary and sufficient. -/
theorem sharp_quorum_threshold {n f q : ℕ} (hq : q ≤ n) :
    UniversalAgreement n f q ↔ n + f < 2 * q := by
  constructor
  · intro safe
    by_contra! hsmall
    let C := intervalCommittee n q
    have hf : C.WithinBudget f := by
      change (intervalCommittee n q).faulty.card ≤ f
      rw [block_fault_count hq]
      omega
    obtain ⟨hL, hR⟩ := block_quorums hq (le_refl q)
    obtain ⟨ha, hb⟩ := block_certificates hL hR
    exact safe C (Finset.card_range n) hf _ (block_signing_honest (fun _ hi => hi)) ha hb
  · intro hs C hn hf signs honest ha hb
    exact Bool.false_ne_true (C.certified_agreement hf (by omega) honest ha hb)

/-- At or below three times the fault budget, a quorum available under withholding
always admits some honest signing history with conflicting certificates. -/
theorem no_safe_available_quorum {n f q : ℕ} (hcap : n ≤ 3 * f) (hlive : q ≤ n - f) :
    ¬ UniversalAgreement n f q := by
  intro safe
  exact DDF.Foundations.CoalitionRigidity.no_bft_quorum_of_le_three_mul hcap
    ⟨q, hlive, (sharp_quorum_threshold (by omega : q ≤ n)).mp safe⟩

/-- Lower bounds on committee and quorum size alone already fail for five witnesses.
Both three-signature certificates share only witness 2, who signs both verdicts. -/
theorem five_witness_counterexample :
    3 * 1 + 1 ≤ (intervalCommittee 5 3).members.card ∧
    2 * 1 + 1 ≤ (leftBlock 3).card ∧ 2 * 1 + 1 ≤ (rightBlock 5 3).card ∧
    (intervalCommittee 5 3).faulty = {2} ∧
    ¬ UniversalAgreement 5 1 3 := by
  refine ⟨by decide, by decide, by decide, by decide, ?_⟩
  rw [sharp_quorum_threshold (by decide : 3 ≤ 5)]
  decide

/-- A run traces received signatures and local final decisions. Each local decision
requires a certificate from that observer's own view at that time. -/
structure FinalizingRun (C : Committee ι) (q : ℕ) where
  signs : ι → Bool → Prop
  honest : C.HonestSigning signs
  received : ℕ → ι → ι → Bool → Prop
  authentic : ∀ t observer i v, received t observer i v → signs i v
  retained : ∀ t u observer i v, t ≤ u → received t observer i v → received u observer i v
  decision : ℕ → ι → Option Bool
  initial : ∀ i, decision 0 i = none
  justified : ∀ t i v, decision t i = some v → C.Certified q (received t i) v
  finality : ∀ t u i v, t ≤ u → decision t i = some v → decision u i = some v

namespace FinalizingRun

variable {C : Committee ι} {q f : ℕ} (run : FinalizingRun C q)

theorem certificate_of_decision {t : ℕ} {i : ι} {v : Bool}
    (h : run.decision t i = some v) : C.Certified q run.signs v := by
  obtain ⟨Q, hQ, hv⟩ := run.justified t i v h
  exact ⟨Q, hQ, fun j hj => run.authentic t i j v (hv j hj)⟩

theorem decisions_agree [DecidableEq ι] {t u : ℕ} {i j : ι} {a b : Bool}
    (hf : C.WithinBudget f) (hs : C.members.card + f < 2 * q)
    (ha : run.decision t i = some a) (hb : run.decision u j = some b) : a = b :=
  C.certified_agreement hf hs run.honest
    (run.certificate_of_decision ha) (run.certificate_of_decision hb)

/-- Two distinct honest members keep opposite finalized decisions from time one. -/
def PermanentSplit : Prop :=
  ∃ a ∈ C.members, ∃ b ∈ C.members, a ≠ b ∧ a ∉ C.faulty ∧ b ∉ C.faulty ∧
    ∀ t, 1 ≤ t → run.decision t a = some false ∧ run.decision t b = some true

/-- By time two every observer has received every signature issued for this instance. -/
def FullyDeliveredByTwo : Prop :=
  ∀ t, 2 ≤ t → ∀ observer i v, run.signs i v → run.received t observer i v

end FinalizingRun

section Delivery

variable [DecidableEq ι] {C : Committee ι} {q : ℕ} {L R : Finset ι}

/-- Each exclusive block first sees its own certificate. Common signers may abstain
from finalizing a local decision, independently of the signatures they issue. -/
def firstVerdict (L R : Finset ι) (i : ι) : Option Bool :=
  if i ∈ L \ R then some false else if i ∈ R \ L then some true else none

def splitRun (hL : C.IsQuorum q L) (hR : C.IsQuorum q R)
    (hcover : L ∩ R ⊆ C.faulty) : FinalizingRun C q where
  signs := blockSigns L R
  honest := block_signing_honest hcover
  received t observer i v := blockSigns L R i v ∧
    (2 ≤ t ∨ (1 ≤ t ∧ firstVerdict L R observer = some v))
  authentic _ _ _ _ h := h.1
  retained := by
    rintro t u observer i v htu ⟨hs, hall | ⟨hone, hv⟩⟩
    · exact ⟨hs, Or.inl (le_trans hall htu)⟩
    · exact ⟨hs, Or.inr ⟨le_trans hone htu, hv⟩⟩
  decision t observer := if t = 0 then none else firstVerdict L R observer
  initial _ := by simp
  justified := by
    intro t observer v h
    by_cases ht : t = 0
    · simp [ht] at h
    · simp only [ite_eq_right ht] at h
      have cert : C.Certified q (blockSigns L R) v := by
        cases v
        · exact (block_certificates hL hR).1
        · exact (block_certificates hL hR).2
      obtain ⟨Q, hQ, hs⟩ := cert
      exact ⟨Q, hQ, fun i hi => ⟨hs i hi, Or.inr ⟨by omega, h⟩⟩⟩
  finality := by
    intro t u observer v htu h
    by_cases ht : t = 0
    · simp [ht] at h
    · have hu : u ≠ 0 := by omega
      simpa only [ite_eq_right ht, ite_eq_right hu] using h

/-- At time one an exclusive observer has every issued signature for its first
verdict. Signatures for the other verdict reach that observer at time two. -/
theorem splitRun_first_view (hL : C.IsQuorum q L) (hR : C.IsQuorum q R)
    (hc : L ∩ R ⊆ C.faulty) {observer i : ι} {v w : Bool}
    (hv : firstVerdict L R observer = some v) :
    (splitRun hL hR hc).received 1 observer i w ↔ blockSigns L R i w ∧ v = w := by
  simp [splitRun, hv]

theorem splitRun_fully_delivered (hL : C.IsQuorum q L) (hR : C.IsQuorum q R)
    (hc : L ∩ R ⊆ C.faulty) : (splitRun hL hR hc).FullyDeliveredByTwo :=
  fun _ ht _ _ _ hs => ⟨hs, Or.inl ht⟩

end Delivery

def intervalRun {n k q : ℕ} (hk : k ≤ n) (hq : q ≤ k) :
    FinalizingRun (intervalCommittee n k) q :=
  splitRun (block_quorums hk hq).1 (block_quorums hk hq).2 (fun _ hi => hi)

theorem intervalRun_fully_delivered {n k q : ℕ} (hk : k ≤ n) (hq : q ≤ k) :
    (intervalRun hk hq).FullyDeliveredByTwo :=
  splitRun_fully_delivered (block_quorums hk hq).1 (block_quorums hk hq).2 _

theorem intervalRun_permanent_split {n k q : ℕ} (hk : k < n) (hpos : 0 < k)
    (hq : q ≤ k) : (intervalRun hk.le hq).PermanentSplit := by
  have h0L : 0 ∈ leftBlock k := Finset.mem_range.mpr hpos
  have h0R : 0 ∉ rightBlock n k := by
    simp only [rightBlock, Finset.mem_Ico]
    omega
  have hlastL : n - 1 ∉ leftBlock k := by
    simp only [leftBlock, Finset.mem_range]
    omega
  have hlastR : n - 1 ∈ rightBlock n k := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
  refine ⟨0, Finset.mem_range.mpr (by omega), n - 1, Finset.mem_range.mpr (by omega),
    by omega, fun hi => h0R (Finset.mem_inter.mp hi).2,
    fun hi => hlastL (Finset.mem_inter.mp hi).1, ?_⟩
  intro t ht
  have ht0 : t ≠ 0 := by omega
  simp [intervalRun, splitRun, firstVerdict, ht0, h0L, h0R, hlastL, hlastR]

/-- Below the boundary every withholding-compatible threshold admits a permanent
split. Three distinct roles require at least three members. The block width is
large enough to include an equivocator even if the threshold itself is tiny. -/
theorem three_f_impossibility {n f q : ℕ} (hn : 3 ≤ n) (hcap : n ≤ 3 * f)
    (hlive : q ≤ n - f) :
    ∃ (C : Committee ℕ) (run : FinalizingRun C q),
      C.members.card = n ∧ C.WithinBudget f ∧
      (∃ i ∈ C.faulty, run.signs i false ∧ run.signs i true) ∧
      run.PermanentSplit ∧ run.FullyDeliveredByTwo := by
  let k := max (n - f) (n / 2 + 1)
  have hk : k < n := by dsimp [k]; omega
  have hpos : 0 < k := by dsimp [k]; omega
  have hq : q ≤ k := le_trans hlive (le_max_left ..)
  have hover : n - k < k := by dsimp [k]; omega
  have hf : (intervalCommittee n k).WithinBudget f := by
    change (intervalCommittee n k).faulty.card ≤ f
    rw [block_fault_count hk.le]
    dsimp [k]
    omega
  let run := intervalRun hk.le hq
  have hL : n - k ∈ leftBlock k := Finset.mem_range.mpr hover
  have hR : n - k ∈ rightBlock n k := Finset.mem_Ico.mpr ⟨le_rfl, by omega⟩
  exact ⟨intervalCommittee n k, run, Finset.card_range n, hf,
    ⟨n - k, Finset.mem_inter.mpr ⟨hL, hR⟩, hL, hR⟩,
    intervalRun_permanent_split hk hpos hq, intervalRun_fully_delivered hk.le hq⟩

/-- On three members the middle signer equivocates. The endpoints each see a
two-signature certificate at time one and keep that decision at every later time. -/
theorem three_witness_split :
    let run := intervalRun (by decide : 2 ≤ 3) (le_refl 2)
    (intervalCommittee 3 2).faulty = {1} ∧
    run.signs 1 false ∧ run.signs 1 true ∧
    (∀ t, 1 ≤ t → run.decision t 0 = some false ∧ run.decision t 2 = some true) ∧
    run.FullyDeliveredByTwo := by
  dsimp only
  refine ⟨by decide, ?_, ?_, ?_, intervalRun_fully_delivered _ _⟩
  · change 1 ∈ leftBlock 2
    decide
  · change 1 ∈ rightBlock 3 2
    decide
  · intro t ht
    have ht0 : t ≠ 0 := by omega
    change (if t = 0 then none else firstVerdict (leftBlock 2) (rightBlock 3 2) 0) = _ ∧
      (if t = 0 then none else firstVerdict (leftBlock 2) (rightBlock 3 2) 2) = _
    rw [ite_eq_right ht0, ite_eq_right ht0]
    decide

end DDF.DeepReality.ByzantineFaultToleranceAndWitnessQuorum
