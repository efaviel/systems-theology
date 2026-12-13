import DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition

/-!
# Auditing an information cascade

Time starts at zero. The public process uses only past votes. The external auditor
also observes the private bit at each time in a fixed set. All posteriors use equal
prior probabilities for the two states.
-/

namespace DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw

open DDF.FrontierDiscovery.EpistemicLockInAndPolarizationPhaseTransition
open State Filter MeasureTheory Set
open scoped Topology Classical

noncomputable section

/-- The public vote and the optional private disclosure at time `i`. -/
def record (A : Set ℕ) (x : Stream) (i : ℕ) : Bool × Option Bool :=
  (vote (stateAt neutral x i) (x i), if i ∈ A then some (x i) else none)

/-- The event that the auditor receives exactly the record seen on `x` before time `n`. -/
def recordFiber (A : Set ℕ) (x : Stream) (n : ℕ) : Set Stream :=
  {y | ∀ i < n, record A y i = record A x i}

/-- Posterior probability of the opposite state on the observed record. -/
def auditedPosteriorError (a : Accuracy) (θ : Bool) (A : Set ℕ) (x : Stream) (n : ℕ) : ℝ :=
  let L := fun v ↦ (law a v).real (recordFiber A x n)
  L (!θ) / (L θ + L (!θ))

private def sensitive (z : State) : Prop := vote z false ≠ vote z true

/-- Times at which at least one channel discloses the signal. -/
def revealed (A : Set ℕ) (x : Stream) : Set ℕ :=
  A ∪ {i | sensitive (stateAt neutral x i)}

private theorem state_step (z : State) (x : Stream) (n : ℕ) :
    stateAt z x (n+1) = update (stateAt z x n) (vote (stateAt z x n) (x n)) := by
  induction n generalizing z x with
  | zero => rfl
  | succ n ih => exact ih (update z (vote z (x 0))) (tail x)

private theorem state_of_record {A : Set ℕ} {x y : Stream} {n : ℕ}
    (h : y ∈ recordFiber A x n) : stateAt neutral y n = stateAt neutral x n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [state_step, state_step]
    exact congrArg₂ update (ih (fun i hi ↦ h i (by omega))) (congrArg Prod.fst (h n (by omega)))

private theorem same_step {A : Set ℕ} {x y : Stream} {i : ℕ}
    (hs : stateAt neutral y i = stateAt neutral x i) :
    record A y i = record A x i ↔ (i ∈ revealed A x → y i = x i) := by
  unfold record
  rw [hs]
  cases hz : stateAt neutral x i <;> by_cases ha : i ∈ A <;>
    simp [revealed, sensitive, hz, ha, vote]

private theorem fiber_iff (A : Set ℕ) (x y : Stream) (n : ℕ) :
    y ∈ recordFiber A x n ↔ ∀ i < n, i ∈ revealed A x → y i = x i := by
  constructor
  · intro h i hi
    exact (same_step (state_of_record (A := A) (fun j hj ↦ h j (hj.trans hi)))).1 (h i hi)
  · induction n with
    | zero => simp [recordFiber]
    | succ n ih =>
      intro h
      have hp := ih (fun i hi ↦ h i (by omega))
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hi | rfl
      · exact hp i hi
      · exact (same_step (state_of_record hp)).2 (h _ (by omega))

/-- On each realized record, its entire fiber is a cylinder fixing precisely the
audited bits and the bits revealed by responsive public votes. -/
theorem recordFiber_eq_cylinder (A : Set ℕ) (x : Stream) (n : ℕ) :
    recordFiber A x n =
      Set.pi ((Finset.range n).filter (· ∈ revealed A x) : Set ℕ) (fun i ↦ {x i}) := by
  ext y
  simp only [fiber_iff, Set.mem_pi, Finset.mem_coe, Finset.mem_filter, Finset.mem_range,
    mem_singleton_iff, and_imp]

theorem record_likelihood (a : Accuracy) (θ : Bool) (A : Set ℕ) (x : Stream) (n : ℕ) :
    (law a θ).real (recordFiber A x n) =
      ∏ i ∈ (Finset.range n).filter (· ∈ revealed A x), mass a θ (x i) := by
  rw [recordFiber_eq_cylinder, measureReal_def,
    Measure.infinitePi_pi _ (fun _ _ ↦ measurableSet_singleton _), ENNReal.toReal_prod]
  apply Finset.prod_congr rfl
  intro i _
  cases θ <;> cases h : x i <;> simp [Accuracy.unit, mass, Accuracy.q]

theorem record_likelihood_pos (a : Accuracy) (θ : Bool) (A : Set ℕ) (x : Stream) (n : ℕ) :
    0 < (law a θ).real (recordFiber A x n) := by
  rw [record_likelihood]
  exact Finset.prod_pos fun _ _ ↦ by unfold mass; split <;> first | exact a.p_pos | exact a.q_pos

/-- Signed majority margin among the selected indices strictly below the horizon. -/
def tally (θ : Bool) (x : Stream) (S : Set ℕ) (n : ℕ) : ℤ :=
  ∑ i ∈ (Finset.range n).filter (· ∈ S), evidence θ (x i)

private theorem tally_step (θ : Bool) (x : Stream) (S : Set ℕ) (n : ℕ) :
    tally θ x S (n+1) = tally θ x S n + if n ∈ S then evidence θ (x n) else 0 := by
  simp only [tally, Finset.sum_filter, Finset.sum_range_succ]

private theorem odds_formula (a : Accuracy) (θ : Bool) (A : Set ℕ) (x : Stream) (n : ℕ) :
    (law a (!θ)).real (recordFiber A x n) / (law a θ).real (recordFiber A x n) =
      (a.q / a.p) ^ tally θ x (revealed A x) n := by
  rw [record_likelihood, record_likelihood, ← Finset.prod_div_distrib]
  have bit (b : Bool) : mass a (!θ) b / mass a θ b = (a.q / a.p) ^ evidence θ b := by
    cases θ <;> cases b <;> simp [mass, evidence]
  simp_rw [bit]
  unfold tally
  generalize (Finset.range n).filter (· ∈ revealed A x) = s
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih => simp [hi, ih, zpow_add₀ (div_pos a.q_pos a.p_pos).ne']

theorem posterior_formula (a : Accuracy) (θ : Bool) (A : Set ℕ) (x : Stream) (n : ℕ) :
    auditedPosteriorError a θ A x n =
      let r := (a.q / a.p) ^ tally θ x (revealed A x) n
      r / (1 + r) := by
  dsimp only
  rw [← odds_formula]
  unfold auditedPosteriorError
  have h := record_likelihood_pos a θ A x n
  have h' := record_likelihood_pos a (!θ) A x n
  field_simp

private theorem raw_tally_grows (a : Accuracy) (θ : Bool) :
    ∀ᵐ x ∂law a θ, Tendsto (balance θ x) atTop atTop := by
  filter_upwards [balance_strong_law a θ] with x hx
  apply (tendsto_intCast_atTop_iff (R := ℝ)).mp
  apply (hx.pos_mul_atTop (sub_pos.mpr a.q_lt_p)
    (tendsto_natCast_atTop_atTop (R := ℝ))).congr'
  filter_upwards [eventually_gt_atTop (0 : ℕ)] with n hn
  exact div_mul_cancel₀ _ (by exact_mod_cast hn.ne')

private theorem score_before_lock (θ : Bool) (x : Stream) (n : ℕ)
    (h : ∀ i < n, sensitive (stateAt neutral x i)) :
    balance θ x n = if θ then score (stateAt neutral x n) else -score (stateAt neutral x n) := by
  induction n with
  | zero => cases θ <;> simp [stateAt, balance, score]
  | succ n ih =>
    have hs := h n (by omega)
    have hp := ih (fun i hi ↦ h i (by omega))
    rw [show balance θ x (n+1) = balance θ x n + evidence θ (x n) by
      simp [balance, Finset.sum_range_succ], hp, state_step]
    cases hz : stateAt neutral x n <;> cases θ <;> cases hb : x n <;>
      simp_all [sensitive, vote, update, evidence, score]

/-- Under either state the stream almost surely reaches a permanent herd. -/
private theorem ae_herd (a : Accuracy) (θ : Bool) :
    ∀ᵐ x ∂law a θ, ∃ N, ∀ i ≥ N, ¬sensitive (stateAt neutral x i) := by
  filter_upwards [raw_tally_grows a θ] with x hx
  obtain ⟨n, hn⟩ := (hx.eventually_gt_atTop 2).exists
  have hex : ∃ i, ¬sensitive (stateAt neutral x i) := by
    by_contra! h
    rw [score_before_lock θ x n (fun i _ ↦ h i)] at hn
    cases hz : stateAt neutral x n <;> cases θ <;> norm_num [hz, score] at hn
  obtain ⟨i, hi⟩ := hex
  have heq : vote (stateAt neutral x i) false = vote (stateAt neutral x i) true :=
    Classical.not_not.mp hi
  obtain ⟨v, hv⟩ : ∃ v, stateAt neutral x i = lock v := by
    rcases (ignores_private_iff _).1 heq with h | h
    · exact ⟨false, h⟩
    · exact ⟨true, h⟩
  obtain ⟨N, hN⟩ := (hits_iff_permanent v neutral x).1 ⟨i, hv⟩
  exact ⟨N, fun j hj hs ↦ hs ((hN j hj false).trans (hN j hj true).symm)⟩

/-- Reading a deterministic infinite subsequence preserves the conditional iid law. -/
theorem audited_subsequence_law (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Infinite) :
    (law a θ).map (fun x : Stream ↦ fun k ↦ x (Nat.nth (· ∈ A) k)) = law a θ :=
  Measure.map_infinitePi_infinitePi_of_inj (Nat.nth_injective hA)

private theorem count_grows {A : Set ℕ} (hA : A.Infinite) :
    Tendsto (Nat.count (· ∈ A)) atTop atTop :=
  (Nat.count_monotone _).tendsto_atTop_atTop fun k ↦
    ⟨Nat.nth (· ∈ A) k, (Nat.count_nth_of_infinite hA k).ge⟩

private theorem tally_subsequence (θ : Bool) (x : Stream) (A : Set ℕ) (n : ℕ) :
    tally θ x A n =
      balance θ (fun k ↦ x (Nat.nth (· ∈ A) k)) (Nat.count (· ∈ A) n) := by
  induction n with
  | zero => simp [tally, balance]
  | succ n ih =>
    rw [tally_step, ih, Nat.count_succ]
    by_cases hn : n ∈ A
    · simp [hn, balance, Finset.sum_range_succ, Nat.nth_count hn]
    · simp [hn]

/-- On calendar time, the majority margin of the audited bits diverges toward the truth. -/
theorem audit_majority_grows (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Infinite) :
    ∀ᵐ x ∂law a θ, Tendsto (tally θ x A) atTop atTop := by
  let f := fun (x : Stream) k ↦ x (Nat.nth (· ∈ A) k)
  have hm : Measurable f := by dsimp [f]; fun_prop
  have hs : ∀ᵐ y ∂(law a θ).map f, Tendsto (balance θ y) atTop atTop := by
    rw [show (law a θ).map f = law a θ from audited_subsequence_law a θ hA]
    exact raw_tally_grows a θ
  filter_upwards [ae_of_ae_map hm.aemeasurable hs] with x hx
  change Tendsto (fun n ↦ tally θ x A n) atTop atTop
  simpa only [tally_subsequence, Function.comp_def, f] using hx.comp (count_grows hA)

/-- If two disclosure sets agree from `N` onward, their tally difference freezes at `N`. -/
private theorem tally_offset (θ : Bool) (x : Stream) {S T : Set ℕ} {N : ℕ}
    (h : ∀ i ≥ N, i ∈ S ↔ i ∈ T) {n : ℕ} (hn : N ≤ n) :
    tally θ x S n - tally θ x T n = tally θ x S N - tally θ x T N := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
    rw [tally_step, tally_step, propext (h k hk)]
    omega

private theorem ae_revealed_grows (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Infinite) :
    ∀ᵐ x ∂law a θ, Tendsto (tally θ x (revealed A x)) atTop atTop := by
  filter_upwards [ae_herd a θ, audit_majority_grows a θ hA] with x hlock hx
  obtain ⟨N, hN⟩ := hlock
  have heq (i : ℕ) (hi : N ≤ i) : i ∈ revealed A x ↔ i ∈ A := by
    simp [revealed, hN i hi]
  apply tendsto_atTop.2
  intro j
  filter_upwards [eventually_ge_atTop N,
    hx.eventually_ge_atTop (j - (tally θ x (revealed A x) N - tally θ x A N))] with n hn h
  have := tally_offset θ x heq hn
  omega

theorem infinite_schedule_learning (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Infinite) :
    ∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ A x) atTop (𝓝 0) := by
  filter_upwards [ae_revealed_grows a θ hA] with x hx
  have hr := div_pos a.q_pos a.p_pos
  have hp := tendsto_rpow_atTop_of_base_lt_one (a.q / a.p) (by linarith)
    ((div_lt_one a.p_pos).2 a.q_lt_p)
  let r := fun n ↦ (a.q / a.p) ^ tally θ x (revealed A x) n
  have ho : Tendsto r atTop (𝓝 0) := by
    simpa only [Function.comp_def, Real.rpow_intCast, r] using
      hp.comp ((tendsto_intCast_atTop_iff (R := ℝ)).2 hx)
  have hd : Tendsto (fun n ↦ 1 + r n) atTop (𝓝 1) := by simpa using ho.const_add 1
  change Tendsto (fun n ↦ auditedPosteriorError a θ A x n) atTop (𝓝 0)
  simpa only [posterior_formula, r, Pi.div_def, zero_div] using
    ho.div hd (by norm_num : (1 : ℝ) ≠ 0)

private theorem positive_posterior (a : Accuracy) (θ : Bool) (A : Set ℕ) (x : Stream) (n : ℕ) :
    0 < auditedPosteriorError a θ A x n := by
  exact div_pos (record_likelihood_pos a (!θ) A x n)
    (add_pos (record_likelihood_pos a θ A x n) (record_likelihood_pos a (!θ) A x n))

private theorem posterior_stops (a : Accuracy) (θ : Bool) {A : Set ℕ} {x : Stream} {N : ℕ}
    (h : ∀ i ≥ N, i ∉ revealed A x) {n : ℕ} (hn : N ≤ n) :
    auditedPosteriorError a θ A x n = auditedPosteriorError a θ A x N := by
  have h' (i : ℕ) (hi : N ≤ i) : i ∈ revealed A x ↔ i ∈ (∅ : Set ℕ) := by simp [h i hi]
  have heq := tally_offset θ x h' hn
  simp only [tally, Set.mem_empty_iff_false, Finset.filter_false, Finset.sum_empty,
    sub_zero] at heq
  simp only [posterior_formula, tally, heq]

private theorem finite_bound {A : Set ℕ} (hA : A.Finite) : ∃ M, ∀ i ∈ A, i < M := by
  obtain ⟨m, hm⟩ := hA.bddAbove
  exact ⟨m+1, fun _ hi ↦ Nat.lt_succ_of_le (hm hi)⟩

/-- With finitely many audits the posterior error eventually equals a strictly positive
random constant, almost surely under each state. -/
theorem finite_schedule_freezes (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Finite) :
    ∀ᵐ x ∂law a θ, ∃ c : ℝ, 0 < c ∧ ∀ᶠ n in atTop, auditedPosteriorError a θ A x n = c := by
  obtain ⟨M, hM⟩ := finite_bound hA
  filter_upwards [ae_herd a θ] with x hx
  obtain ⟨N, hN⟩ := hx
  refine ⟨_, positive_posterior a θ A x (max N M), ?_⟩
  filter_upwards [eventually_ge_atTop (max N M)] with n hn
  apply posterior_stops a θ _ hn
  intro i hi
  exact fun h ↦ h.elim (fun ha ↦ (Nat.not_lt_of_ge ((le_max_right _ _).trans hi)) (hM i ha))
    (hN i ((le_max_left _ _).trans hi))

private theorem finite_schedule_failure (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Finite) :
    ∀ᵐ x ∂law a θ, ¬Tendsto (auditedPosteriorError a θ A x) atTop (𝓝 0) := by
  filter_upwards [finite_schedule_freezes a θ hA] with x ⟨c, hc, heq⟩ hx
  have hlim : Tendsto (auditedPosteriorError a θ A x) atTop (𝓝 c) :=
    tendsto_const_nhds.congr' (heq.mono fun _ h ↦ h.symm)
  exact hc.ne' (tendsto_nhds_unique hlim hx)

/-- For either fixed true state, the auditor's posterior is strongly consistent
exactly when the deterministic audit schedule is infinite. -/
theorem audited_cascade_consistent_iff_infinite_schedule (a : Accuracy) (θ : Bool) (A : Set ℕ) :
    (∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ A x) atTop (𝓝 0)) ↔ A.Infinite := by
  refine ⟨fun h hfin ↦ ?_, infinite_schedule_learning a θ⟩
  obtain ⟨x, hx, hf⟩ := (h.and (finite_schedule_failure a θ hfin)).exists
  exact hf hx

/-- The probability of recovery itself takes only the two extreme values. -/
theorem recovery_probability (a : Accuracy) (θ : Bool) (A : Set ℕ) :
    (law a θ).real {x | Tendsto (auditedPosteriorError a θ A x) atTop (𝓝 0)} =
      if A.Infinite then 1 else 0 := by
  by_cases hA : A.Infinite
  · rw [ite_eq_left hA]
    calc
      _ = (law a θ).real univ := by
        apply measureReal_congr
        filter_upwards [infinite_schedule_learning a θ hA] with x hx
        exact iff_of_true hx (mem_univ x)
      _ = 1 := by simp
  · rw [ite_eq_right hA]
    calc
      _ = (law a θ).real ∅ := by
        apply measureReal_congr
        filter_upwards [finite_schedule_failure a θ (Set.not_infinite.mp hA)] with x hx
        exact iff_of_false hx (notMem_empty x)
      _ = 0 := by simp

/-- A cylinder of initially wrong signals, with an unrestricted infinite tail. -/
def wrongPrefix (θ : Bool) (M : ℕ) : Set Stream := rawPrefix (fun _ ↦ !θ) (M+2)

theorem wrongPrefix_probability (a : Accuracy) (θ : Bool) (M : ℕ) :
    (law a θ).real (wrongPrefix θ M) = (1 - a.p) ^ (M+2) := by
  rw [wrongPrefix, raw_prefix_mass]
  cases θ <;> simp [mass, Accuracy.q]

/-- On the wrong cylinder every later vote copies the wrong herd, and the auditor
strictly favors that herd even after the last audit. -/
theorem wrongPrefix_error_floor (a : Accuracy) (θ : Bool) {A : Set ℕ} {M : ℕ}
    (hM : ∀ i ∈ A, i < M) {x : Stream} (hx : x ∈ wrongPrefix θ M) :
    ∀ n ≥ M+2, (∀ b, vote (stateAt neutral x n) b = !θ) ∧
      1 / 2 < auditedPosteriorError a θ A x n := by
  have hw (i : ℕ) (hi : i < M+2) : x i = !θ := hx i (Finset.mem_range.mpr hi)
  have herd (i : ℕ) (hi : 2 ≤ i) := first_two_wrong_lock θ x (hw 0 (by omega))
    (hw 1 (by omega)) hi
  intro n hn
  refine ⟨herd n (by omega), ?_⟩
  have stop (i : ℕ) (hi : M+2 ≤ i) : i ∉ revealed A x := by
    intro h
    rcases h with ha | hs
    · have := hM i ha
      omega
    · exact hs ((herd i (by omega) false).trans (herd i (by omega) true).symm)
  rw [posterior_stops a θ stop hn, posterior_formula]
  let s := (Finset.range (M+2)).filter (· ∈ revealed A x)
  have h₀ : 0 ∈ s := Finset.mem_filter.mpr
    ⟨Finset.mem_range.mpr (by omega), Or.inr (by change false ≠ true; decide)⟩
  have hb : tally θ x (revealed A x) (M+2) = -(s.card : ℤ) := by
    calc
      _ = ∑ _i ∈ s, (-1 : ℤ) := by
        apply Finset.sum_congr rfl
        intro i hi
        rw [hw i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)]
        cases θ <;> rfl
      _ = _ := by simp
  have hneg : tally θ x (revealed A x) (M+2) < 0 := by
    rw [hb, neg_lt_zero]
    exact_mod_cast Finset.card_pos.mpr ⟨0, h₀⟩
  have hr := (one_lt_zpow_iff_right_of_lt_one₀ (div_pos a.q_pos a.p_pos)
    ((div_lt_one a.p_pos).2 a.q_lt_p)).2 hneg
  apply (lt_div_iff₀ (by linarith)).2
  linarith

/-- At each sufficiently late horizon, the probability that the record strictly
favors the wrong state is at least the mass of the explicit cylinder. -/
theorem finite_schedule_decision_error_floor (a : Accuracy) (θ : Bool) {A : Set ℕ} {M : ℕ}
    (hM : ∀ i ∈ A, i < M) {n : ℕ} (hn : M+2 ≤ n) :
    0 < (1 - a.p) ^ (M+2) ∧ (1 - a.p) ^ (M+2) ≤
      (law a θ).real {x | 1 / 2 < auditedPosteriorError a θ A x n} := by
  refine ⟨pow_pos a.q_pos _, ?_⟩
  rw [← wrongPrefix_probability a θ M]
  exact measureReal_mono (fun _ hx ↦ (wrongPrefix_error_floor a θ hM hx n hn).2)

private theorem measurable_prefix_event (n : ℕ) (E : Set Stream)
    (h : ∀ x y : Stream, (∀ i < n, x i = y i) → (x ∈ E ↔ y ∈ E)) : MeasurableSet E := by
  let cut := fun (x : Stream) (i : Fin n) ↦ x i
  let extend := fun (v : Fin n → Bool) (i : ℕ) ↦ if hi : i < n then v ⟨i, hi⟩ else false
  have hm : Measurable cut := by dsimp [cut]; fun_prop
  have heq : E = cut ⁻¹' {v | extend v ∈ E} := by
    ext x
    exact h x (extend (cut x)) (fun i hi ↦ by simp [extend, cut, hi])
  rw [heq]
  exact hm (Set.to_countable _).measurableSet

private theorem vanishing_probability {μ : Measure Stream} [IsProbabilityMeasure μ]
    {E : ℕ → Set Stream} (hm : ∀ n, MeasurableSet (E n))
    (h : ∀ᵐ x ∂μ, ∀ᶠ n in atTop, x ∉ E n) :
    Tendsto (fun n ↦ μ.real (E n)) atTop (𝓝 0) := by
  have he : Tendsto (fun n ↦ μ (E n)) atTop (𝓝 (μ ∅)) :=
    tendsto_measure_of_ae_tendsto_indicator_of_isFiniteMeasure atTop MeasurableSet.empty hm
      (by simpa using h)
  simpa only [measureReal_def, Function.comp_def, measure_empty, ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal (by simp : μ ∅ ≠ ⊤)).comp he

/-- Even counting ties as failures, the error probability of the audit-only majority
converges to zero in calendar time. -/
theorem audit_majority_error_probability (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Infinite) :
    Tendsto (fun n ↦ (law a θ).real {x | tally θ x A n ≤ 0}) atTop (𝓝 0) := by
  apply vanishing_probability
  · intro n
    apply measurable_prefix_event
    intro x y h
    have heq : tally θ x A n = tally θ y A n := Finset.sum_congr rfl
      (fun i hi ↦ congrArg _ (h i (Finset.mem_range.mp (Finset.mem_filter.mp hi).1)))
    simp only [mem_ofPred_eq, heq]
  · filter_upwards [audit_majority_grows a θ hA] with x hx
    exact (hx.eventually_gt_atTop 0).mono fun _ hn ↦ not_le.mpr hn

/-- The full-record Bayes decision has vanishing error probability, also if ties
are counted against the true state. -/
theorem audited_bayes_error_probability (a : Accuracy) (θ : Bool) {A : Set ℕ} (hA : A.Infinite) :
    Tendsto (fun n ↦ (law a θ).real {x | 1 / 2 ≤ auditedPosteriorError a θ A x n})
      atTop (𝓝 0) := by
  apply vanishing_probability
  · intro n
    apply measurable_prefix_event
    intro x y h
    have hr := (fiber_iff A y x n).2 (fun i hi _ ↦ h i hi)
    have heq : recordFiber A x n = recordFiber A y n := by
      ext z
      exact ⟨fun hz i hi ↦ (hz i hi).trans (hr i hi),
        fun hz i hi ↦ (hz i hi).trans (hr i hi).symm⟩
    simp only [mem_ofPred_eq, auditedPosteriorError, heq]
  · filter_upwards [infinite_schedule_learning a θ hA] with x hx
    exact (hx.eventually_lt_const (by norm_num : (0 : ℝ) < 1 / 2)).mono fun _ hn ↦ not_le.mpr hn

/-- The audit at time one is followed by audits at two, four, eight, and so on. -/
def powersOfTwo : Set ℕ := range fun k : ℕ ↦ 2 ^ k

/-- The proportion of times audited by the powers-of-two schedule tends to zero. -/
theorem powersOfTwo_density_zero :
    Tendsto (fun n : ℕ ↦ (Nat.count (· ∈ powersOfTwo) n : ℝ) / n) atTop (𝓝 0) := by
  have hcount (n : ℕ) : Nat.count (· ∈ powersOfTwo) n ≤ Nat.log 2 n + 1 := by
    rw [Nat.count_eq_card_filter_range]
    let exponents := Finset.range (Nat.log 2 n + 1)
    calc
      _ ≤ (exponents.image (fun k ↦ 2 ^ k)).card := by
        apply Finset.card_le_card
        intro i hi
        obtain ⟨hin, k, rfl⟩ := Finset.mem_filter.mp hi
        exact Finset.mem_image.mpr ⟨k, Finset.mem_range.mpr
          (Nat.lt_succ_of_le (Nat.le_log_of_pow_le (by decide) (Finset.mem_range.mp hin).le)), rfl⟩
      _ ≤ exponents.card := Finset.card_image_le
      _ = _ := Finset.card_range _
  have hl : Tendsto (fun n : ℕ ↦ Real.logb 2 n / n) atTop (𝓝 0) := by
    simpa only [Function.comp_def, id_eq] using
      (Real.isLittleO_logb_id_atTop (b := 2)).tendsto_div_nhds_zero.comp
        (tendsto_natCast_atTop_atTop (R := ℝ))
  have h1 : Tendsto (fun n : ℕ ↦ (1 : ℝ) / n) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_natCast_atTop_atTop
  apply squeeze_zero' (Eventually.of_forall fun _ ↦ by positivity) _ (by simpa using hl.add h1)
  filter_upwards [eventually_ge_atTop (1 : ℕ)] with n hn
  have hf : (Nat.log 2 n : ℝ) ≤ Real.logb 2 n := by
    rw [← Real.natFloor_logb_natCast]
    exact Nat.floor_le (Real.logb_nonneg (by norm_num) (by exact_mod_cast hn))
  have hc : (Nat.count (· ∈ powersOfTwo) n : ℝ) ≤ (Nat.log 2 n : ℝ) + 1 := by
    exact_mod_cast hcount n
  rw [← one_div, ← add_div]
  exact div_le_div_of_nonneg_right (by linarith) (Nat.cast_nonneg n)

theorem powersOfTwo_learning (a : Accuracy) (θ : Bool) :
    ∀ᵐ x ∂law a θ, Tendsto (auditedPosteriorError a θ powersOfTwo x) atTop (𝓝 0) :=
  infinite_schedule_learning a θ (infinite_range_of_injective
    (pow_right_strictMono₀ (by decide : 1 < (2 : ℕ))).injective)

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  let mut checked : Nat := 0
  for (name, info) in (← getEnv).constants.map₂ do
    if info.isTheorem then
      for dep in ← collectAxioms name do
        unless allowed.contains dep do
          throwError "Unexpected foundation {dep} in {name}"
      checked := checked + 1
  logInfo m!"Checked foundational dependencies of {checked} local theorems."

end
end DDF.FrontierDiscovery.AuditedCascadeInfiniteScheduleZeroOneLaw
