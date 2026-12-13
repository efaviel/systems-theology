import DDF.Reality.InverseDivinitySolver

/-!
# Which observations could identify the source?

The policy oracle exposes every solver constraint in every mode. A proposed
extension predicts a panel of scores indexed by an intervention and a response.
Each hypothesis may fit its own row and column effects. A finite closed walk
detects precisely the discrepancies that survive those effects and bounded error.
-/

namespace DDF.Reality.SourceDiscrimination

open DDF.Reality.InverseDivinitySolver
open DDF.Reality.SilhouetteIdentifiability

abbrev Query := PolicyMode × RealityConstraint

def oracle (m : SourceModel) (q : Query) : Bool :=
  realizesConstraint (policyRealization m q.1) q.2

/-- Every eligible realization of the actual search has a mode, including
the aggregate model after its unsupported extension has been removed. -/
theorem admissible_iff_mode (m : SourceModel) (z : NuisancePolicyProfile) :
    AdmissibleFor m z ↔ ∃ p, z = policyRealization m p := by
  have filter_eq :
      (candidateRealizations m).filter (eligiblePolicy m) =
        [policyRealization m .native, policyRealization m .regularity,
          policyRealization m .disclosure] := by
    cases m <;> decide
  rw [admissible_iff_eligible, ← List.mem_filter, filter_eq]
  simp only [List.mem_cons, List.not_mem_nil, or_false]
  constructor
  · rintro (h | h | h)
    · exact ⟨.native, h⟩
    · exact ⟨.regularity, h⟩
    · exact ⟨.disclosure, h⟩
  · rintro ⟨p, rfl⟩
    cases p <;> simp

/-- One mode must answer the whole list, even with repeats. -/
theorem feasible_iff_oracle (m : SourceModel) (cs : List RealityConstraint) :
    m ∈ feasibleModels cs ↔ ∃ p, ∀ c ∈ cs, oracle m (p, c) = true := by
  rw [solver_sound_and_complete]
  simp only [JointlyFeasible, admissible_iff_mode]
  constructor
  · rintro ⟨_, ⟨p, rfl⟩, h⟩
    exact ⟨p, h⟩
  · rintro ⟨p, h⟩
    exact ⟨_, ⟨p, rfl⟩, h⟩

private def queries :=
  [PolicyMode.native, .regularity, .disclosure].flatMap fun p =>
    constraintsESNR.map fun c => (p, c)

/-- All eighteen policy answers induce exactly the original five blocks. -/
theorem oracle_eq_iff_same_class (m n : SourceModel) :
    oracle m = oracle n ↔ sameCompatClass m n = true := by
  have check : queries.map (oracle m) = queries.map (oracle n) ↔
      sameCompatClass m n = true := by
    cases m <;> cases n <;> decide
  rw [← check, List.map_inj_left]
  constructor
  · intro e q _
    exact congrFun e q
  · intro e
    funext q
    exact e q (by rcases q with ⟨p, c⟩; cases p <;> cases c <;> decide)

/-- The state can store past answers, a stop decision, or a fixed random tape. -/
def process {S : Type} (ask : S → Query) (update : S → Bool → S)
    (read : Query → Bool) (initial : S) : ℕ → S :=
  fun k => (fun s => update s (read (ask s)))^[k] initial

/-- Equality of entire adaptive histories, with no horizon chosen in advance.
Conversely, any split between classes has a one-step witness. -/
theorem adaptive_equivalence_iff_same_class (m n : SourceModel) :
    (∀ (S : Type) (ask : S → Query) (update : S → Bool → S) (s : S),
      process ask update (oracle m) s = process ask update (oracle n) s) ↔
      sameCompatClass m n = true := by
  rw [← oracle_eq_iff_same_class]
  constructor
  · intro h
    funext q
    exact congrFun (h Bool (fun _ => q) (fun _ b => b) false) 1
  · intro h _ _ _ _
    rw [h]

def policyRoom : Room SourceModel Query where
  Obs _ := Bool
  read q m := oracle m q

theorem survivor_oracles :
    oracle .personalLogosConstrainedCorner = oracle .impersonalBearerOrder :=
  (oracle_eq_iff_same_class _ _).mpr (by decide)

/-- Even giving access to selected modes cannot recover the subject. -/
theorem subject_hidden (active : Set Query) :
    ¬ ∃ f : (∀ q : active, policyRoom.Obs q.1) → OrderSubjectKind,
      ∀ m, f (policyRoom.jointRead active m) = (nativeRealization m).subjectKind :=
  not_identifiable_of_equiv_diff policyRoom active (fun m => (nativeRealization m).subjectKind)
    (s := .personalLogosConstrainedCorner) (t := .impersonalBearerOrder)
    (fun q _ => congrFun survivor_oracles q) (by decide)

/-! ## Calibration and finite witnesses -/

abbrev Panel (A B : Type) := A → B → ℝ

variable {A B : Type}

/-- The observer may miscalibrate every intervention and every response channel
separately. The residual at each cell has a common absolute error bound. -/
def Fits (ε : ℝ) (forecast report : Panel A B) : Prop :=
  ∃ (row : A → ℝ) (col : B → ℝ), ∀ a b,
    |(report - forecast) a b - row a - col b| ≤ ε

/-- The cost of fitting a common report splits equally at the midpoint. -/
theorem overlap_iff_double_radius (ε : ℝ) (F G : Panel A B) :
    (∃ Y, Fits ε F Y ∧ Fits ε G Y) ↔ Fits (2 * ε) G F := by
  constructor
  · rintro ⟨Y, ⟨r, c, h⟩, ⟨s, d, k⟩⟩
    refine ⟨s - r, d - c, fun a b => ?_⟩
    have h₁ := abs_le.mp (h a b)
    have h₂ := abs_le.mp (k a b)
    simp only [Pi.sub_apply] at h₁ h₂ ⊢
    rw [abs_le]
    constructor <;> linarith
  · rintro ⟨r, c, h⟩
    refine ⟨fun a b => (F a b + G a b) / 2,
      ⟨fun a => -r a / 2, fun b => -c b / 2, ?_⟩,
      ⟨fun a => r a / 2, fun b => c b / 2, ?_⟩⟩
    all_goals
      intro a b
      have hh := abs_le.mp (h a b)
      simp only [Pi.sub_apply] at hh ⊢
      rw [abs_le]
      constructor <;> linarith

/-- Each step compares two interventions in the same response channel.
The indices record the endpoint, number of steps and signed sum. -/
inductive Walk (D : Panel A B) (start : A) : A → ℕ → ℝ → Prop
  | nil : Walk D start start 0 0
  | step {x : A} {n : ℕ} {w : ℝ} (path : Walk D start x n w) (b : B) (y : A) :
      Walk D start y (n + 1) (w + (D x b - D y b))

/-- Closing the walk cancels the intervention offsets as well. -/
def Separates (ε : ℝ) (F G : Panel A B) : Prop :=
  ∃ a n w, Walk (F - G) a a n w ∧ 4 * ε * n < w

private theorem walk_bound {D : Panel A B} {ε : ℝ} {r : A → ℝ} {c : B → ℝ}
    (h : ∀ a b, |D a b - r a - c b| ≤ 2 * ε)
    {a x : A} {n : ℕ} {w : ℝ} (p : Walk D a x n w) :
    w ≤ 4 * ε * n + r a - r x := by
  induction p with
  | nil => simp
  | @step x n w p b y ih =>
    push_cast
    linarith [(abs_le.mp (h x b)).2, (abs_le.mp (h y b)).1]

/-- Even with infinitely many interventions a finite obstruction suffices.
With no obstruction, shortest path infima give consistent row offsets. -/
private theorem offsets_of_walk_bound [Nonempty A] [Nonempty B]
    (D : Panel A B) (ε : ℝ)
    (bound : ∀ a n w, Walk D a a n w → w ≤ 4 * ε * n) :
    ∃ (r : A → ℝ) (c : B → ℝ), ∀ a b, |D a b - r a - c b| ≤ 2 * ε := by
  obtain ⟨root⟩ := ‹Nonempty A›
  obtain ⟨base⟩ := ‹Nonempty B›
  let costs (x : A) : Set ℝ := {z | ∃ n w, Walk D root x n w ∧ z = 4 * ε * n - w}
  have reach (x : A) : (costs x).Nonempty :=
    ⟨_, _, _, (Walk.nil (D := D) (start := root)).step base x, rfl⟩
  have lower (x : A) : BddBelow (costs x) := by
    refine ⟨D x base - D root base - 4 * ε, ?_⟩
    rintro _ ⟨n, w, p, rfl⟩
    have loop := bound _ _ _ (p.step base root)
    push_cast at loop
    linarith
  let r (x : A) := sInf (costs x)
  have edge (x y : A) (b : B) : r y + (D x b - D y b) - 4 * ε ≤ r x := by
    apply le_csInf (reach x)
    rintro _ ⟨n, w, p, rfl⟩
    have h : r y ≤ 4 * ε * ↑(n + 1) - (w + (D x b - D y b)) :=
      csInf_le (lower y) ⟨_, _, p.step b y, rfl⟩
    push_cast at h
    linarith
  let tops (b : B) := Set.range fun x => D x b - r x + 2 * ε
  have low (x : A) (b : B) : D x b - r x - 2 * ε ∈ lowerBounds (tops b) := by
    rintro _ ⟨y, rfl⟩
    linarith [edge x y b]
  refine ⟨r, fun b => sInf (tops b), fun a b => ?_⟩
  have h₁ : sInf (tops b) ≤ D a b - r a + 2 * ε :=
    csInf_le ⟨_, low a b⟩ ⟨a, rfl⟩
  have h₂ : D a b - r a - 2 * ε ≤ sInf (tops b) :=
    le_csInf ⟨_, a, rfl⟩ (low a b)
  rw [abs_le]
  constructor <;> linarith

theorem separation_iff_no_common_report [Nonempty A] [Nonempty B]
    (ε : ℝ) (F G : Panel A B) :
    Separates ε F G ↔ ¬ ∃ Y, Fits ε F Y ∧ Fits ε G Y := by
  rw [overlap_iff_double_radius]
  constructor
  · rintro ⟨_, _, _, p, excess⟩ ⟨r, c, h⟩
    linarith [walk_bound (D := F - G) h p]
  · intro h
    by_contra hn
    apply h
    apply offsets_of_walk_bound
    intro a n w p
    exact le_of_not_gt fun gt => hn ⟨a, n, w, p, gt⟩

/-! ## Testing extensions of the surviving models -/

/-- These are extra empirical or causal commitments. Each possible prior,
attribution or response policy supplies a whole panel under a survivor. -/
structure Extension (A B : Type) where
  allowed : SourceModel → Set (Panel A B)
  possible : ∀ m ∈ feasibleModels constraintsESNR, (allowed m).Nonempty

/-- The decoder sees the entire original oracle and a new calibrated report.
The predicted panel and the nuisance parameters are hidden from it. -/
def Recovers (E : Extension A B) (ε : ℝ) : Prop :=
  ∃ decode : (Query → Bool) → Panel A B → OrderSubjectKind,
    ∀ m ∈ feasibleModels constraintsESNR, ∀ F ∈ E.allowed m, ∀ Y, Fits ε F Y →
      decode (oracle m) Y = (nativeRealization m).subjectKind

theorem survivor_recovery_iff [Nonempty A] [Nonempty B]
    (E : Extension A B) (ε : ℝ) :
    Recovers E ε ↔
      ∀ F ∈ E.allowed .personalLogosConstrainedCorner, ∀ G ∈ E.allowed .impersonalBearerOrder,
        Separates ε F G := by
  classical
  constructor
  · rintro ⟨decode, correct⟩ F hF G hG
    rw [separation_iff_no_common_report]
    rintro ⟨Y, h, k⟩
    have p := correct _ feasible_under_E_S_N_R.2.2.1 F hF Y h
    have i := correct _ feasible_under_E_S_N_R.2.1 G hG Y k
    rw [survivor_oracles, i] at p
    contradiction
  · intro h
    refine ⟨fun _ Y =>
      if ∃ F ∈ E.allowed .personalLogosConstrainedCorner, Fits ε F Y then
        .personalSubject else .impersonalOrder, ?_⟩
    intro m hm G hG Y k
    rw [feasible_under_E_S_N_R.1] at hm
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hm
    rcases hm with rfl | rfl
    · have no : ¬ ∃ F ∈ E.allowed .personalLogosConstrainedCorner, Fits ε F Y := by
        rintro ⟨F, hF, u⟩
        exact (separation_iff_no_common_report ε F G).mp (h F hF G hG) ⟨Y, u, k⟩
      exact ite_eq_right no
    · exact ite_eq_left ⟨G, hG, k⟩

/-- One shared forecast destroys universal recovery, however accurate the panel. -/
theorem attribution_collision (E : Extension A B) {ε : ℝ} (hε : 0 ≤ ε)
    {F : Panel A B} (p : F ∈ E.allowed .personalLogosConstrainedCorner)
    (i : F ∈ E.allowed .impersonalBearerOrder) : ¬ Recovers E ε := by
  rintro ⟨decode, correct⟩
  have fits : Fits ε F F := ⟨0, 0, by simp [hε]⟩
  have hp := correct _ feasible_under_E_S_N_R.2.2.1 F p F fits
  have hi := correct _ feasible_under_E_S_N_R.2.1 F i F fits
  rw [survivor_oracles, hi] at hp
  contradiction

/-! ## What an anchored intervention buys -/

def interaction (D : Panel Bool Bool) : ℝ :=
  D false false - D false true - D true false + D true true

/-- For a binary panel the four-cell contrast is a complete test.
For the converse, spread the signed discrepancy evenly over the cells. -/
theorem binary_separation_iff (F G : Panel Bool Bool) (ε : ℝ) :
    Separates ε F G ↔ 8 * ε < |interaction (F - G)| := by
  rw [separation_iff_no_common_report, overlap_iff_double_radius, ← not_le]
  apply not_congr
  constructor
  · rintro ⟨r, c, h⟩
    have h₀ := abs_le.mp (h false false)
    have h₁ := abs_le.mp (h false true)
    have h₂ := abs_le.mp (h true false)
    have h₃ := abs_le.mp (h true true)
    rw [abs_le, interaction]
    constructor <;> linarith
  · intro h
    rw [abs_le, interaction] at h
    let D := F - G
    let t := interaction D / 4
    refine ⟨fun x => D x false + (if x then t else -t),
      fun y => if y then D false true - D false false + 2 * t else 0, fun x y => ?_⟩
    cases x <;> cases y <;> simp only [Bool.false_eq_true, ↓reduceIte, abs_le, t,
      interaction, D] <;> constructor <;> linarith

/-- The two existing factorizations agree before intervening. Holding the
meaning of the intermediate states fixed makes their response laws distinct.
Allowing the code to swap restores the ambiguity exactly. -/
def response (C : LayeredChannel Bool Bool Bool) : Panel Bool Bool :=
  fun x y => ((C.downstream x).prob y : ℝ)

theorem anchored_intervention (ε : ℝ) :
    (∀ u, decompositionChannelA.observableLaw u = decompositionChannelB.observableLaw u) ∧
    (Separates ε (response decompositionChannelA) (response decompositionChannelB) ↔
      ε < 1 / 4) ∧
    response decompositionChannelA = fun x y => response decompositionChannelB (!x) y := by
  refine ⟨same_history_different_decompositions_fixture.2.2, ?_, ?_⟩
  · rw [binary_separation_iff]
    norm_num [interaction, response, decompositionChannelA, decompositionChannelB]
    constructor <;> intro h <;> linarith
  · funext x y
    cases x <;> rfl

/-! ## A shared mixture weight across the four cells -/

/-- An extension using the two laws of the existing coupling example.
The real numbers here are scores of joint cells before calibration. -/
def mixture (p : ℝ) : Panel Bool Bool := fun x y =>
  p * (coupledJointDist.prob (x, y) : ℝ) + (1 - p) * (independentJointDist.prob (x, y) : ℝ)

theorem mixture_cell (p : ℝ) (x y : Bool) :
    mixture p x y = if x = y then (1 + p) / 4 else (1 - p) / 4 := by
  cases x <;> cases y <;>
    norm_num [mixture, coupledJointDist, independentJointDist] <;> ring

theorem mixture_marginals (p : ℝ) (b : Bool) :
    (∑ x, mixture p x b) = 1 / 2 ∧ (∑ y, mixture p b y) = 1 / 2 := by
  cases b <;> simp [mixture_cell] <;> ring

/-- The two rows can have arbitrarily different baselines. The four cells
still detect exactly the gap strictly beyond eight times the error. -/
theorem mixture_separation_iff (p q ε : ℝ) :
    Separates ε (mixture p) (mixture q) ↔ 8 * ε < |p - q| := by
  have contrast : interaction (mixture p - mixture q) = p - q := by
    simp [interaction, mixture_cell]
    ring
  rw [binary_separation_iff, contrast]

/-- Two explicit additional restrictions. Their attachment to a source requires
independent argument. Each rival uses one weight for its entire panel. -/
def bands (a b : Set.Icc (0 : ℝ) 1) : Extension Bool Bool where
  allowed m := mixture '' (if m = .personalLogosConstrainedCorner then
    Set.Icc (a : ℝ) 1 else Set.Icc 0 (b : ℝ))
  possible m _ := by
    by_cases h : m = .personalLogosConstrainedCorner
    · exact ⟨_, a, by simp [h, a.property.2], rfl⟩
    · exact ⟨_, b, by simp [h, b.property.1], rfl⟩

/-- Meeting at a boundary already blocks a uniformly correct decoder. -/
theorem bands_recovery_iff (a b : Set.Icc (0 : ℝ) 1) {ε : ℝ} (hε : 0 ≤ ε) :
    Recovers (bands a b) ε ↔ (b : ℝ) + 8 * ε < a := by
  rw [survivor_recovery_iff]
  simp only [bands, Set.forall_mem_image, mixture_separation_iff]
  change (∀ p ∈ Set.Icc (a : ℝ) 1, ∀ q ∈ Set.Icc 0 (b : ℝ),
    8 * ε < |p - q|) ↔ _
  constructor
  · intro h
    by_cases hab : (a : ℝ) ≤ b
    · have k := h a ⟨le_rfl, a.property.2⟩ a ⟨a.property.1, hab⟩
      rw [sub_self, abs_zero] at k
      linarith
    · have k := h a ⟨le_rfl, a.property.2⟩ b ⟨b.property.1, le_rfl⟩
      rw [abs_of_nonneg (sub_nonneg.mpr (le_of_not_ge hab))] at k
      linarith
  · rintro h p ⟨hp, _⟩ q ⟨_, hq⟩
    exact lt_of_lt_of_le (by linarith) (le_abs_self (p - q))

/-! ## Can one fixed finite design serve the whole family? -/

/-- On these cells no two separately fitted reports can agree. -/
def DisjointOn (ε : ℝ) (s : Finset (A × B)) : Set (Panel A B × Panel A B) :=
  {z | ∀ X Y, Fits ε z.1 X → Fits ε z.2 Y →
    (∀ q ∈ s, X q.1 q.2 = Y q.1 q.2) → False}

private theorem walk_readout {D : Panel A B} {a x : A} {n : ℕ} {w : ℝ}
    (p : Walk D a x n w) :
    ∃ (s : Finset (A × B)) (v : Panel A B → ℝ), Continuous v ∧ v D = w ∧
      (∀ U, Walk U a x n (v U)) ∧
      ∀ U V, (∀ q ∈ s, U q.1 q.2 = V q.1 q.2) → v U = v V := by
  classical
  induction p with
  | nil => exact ⟨∅, fun _ => 0, continuous_const, rfl, fun _ => .nil, fun _ _ _ => rfl⟩
  | @step x n w p b y ih =>
    obtain ⟨s, v, hv, he, hw, hc⟩ := ih
    refine ⟨insert (x, b) (insert (y, b) s), fun U => v U + (U x b - U y b),
      hv.add (Continuous.sub ((continuous_apply b).comp (continuous_apply x))
        ((continuous_apply b).comp (continuous_apply y))), by simp only [he],
      fun U => (hw U).step b y, ?_⟩
    intro U V h
    have hx : U x b = V x b := h (x, b) (by simp)
    have hy : U y b = V y b := h (y, b) (by simp)
    simp only [hx, hy, hc U V (fun q hq => h q (by simp [hq]))]

private theorem finite_neighborhood {F G : Panel A B} {ε : ℝ} (h : Separates ε F G) :
    ∃ s, (F, G) ∈ interior (DisjointOn ε s) := by
  obtain ⟨a, n, w, path, gt⟩ := h
  obtain ⟨s, v, hv, he, hw, hc⟩ := walk_readout path
  let U : Set (Panel A B × Panel A B) := {z | 4 * ε * n < v (z.1 - z.2)}
  have ho : IsOpen U :=
    isOpen_lt continuous_const (hv.comp (continuous_fst.sub continuous_snd))
  have hm : (F, G) ∈ U := by
    change 4 * ε * n < v (F - G)
    rwa [he]
  refine ⟨s, interior_maximal (show U ⊆ DisjointOn ε s from ?_) ho hm⟩
  rintro ⟨P, Q⟩ hPQ X Y ⟨r, c, hX⟩ ⟨t, d, hY⟩ agree
  change 4 * ε * n < v (P - Q) at hPQ
  let D := (P - Q) - (X - Y)
  have eq : v (P - Q) = v D := by
    apply hc
    intro q hq
    simp [D, agree q hq]
  have bound : ∀ i j, |D i j - (t - r) i - (d - c) j| ≤ 2 * ε := by
    intro i j
    have u := abs_le.mp (hX i j)
    have k := abs_le.mp (hY i j)
    simp only [D, Pi.sub_apply, abs_le] at u k ⊢
    constructor <;> linarith
  linarith [walk_bound bound (hw D)]

/-- Compactness in pointwise convergence promotes pairwise witnesses to a
single finite set of measurements chosen before the nuisance is known. -/
theorem compact_recovery_iff_finite [Nonempty A] [Nonempty B]
    (E : Extension A B) (ε : ℝ)
    (hp : IsCompact (E.allowed .personalLogosConstrainedCorner))
    (hi : IsCompact (E.allowed .impersonalBearerOrder)) :
    Recovers E ε ↔ ∃ s, (E.allowed .personalLogosConstrainedCorner ×ˢ
      E.allowed .impersonalBearerOrder) ⊆ DisjointOn ε s := by
  classical
  rw [survivor_recovery_iff]
  constructor
  · intro h
    let U (s : Finset (A × B)) := interior (DisjointOn ε s)
    have mono : Monotone U := by
      intro s t hst
      apply interior_mono
      exact fun _ u X Y f g eq => u X Y f g (fun q hq => eq q (hst hq))
    have cover : (E.allowed .personalLogosConstrainedCorner ×ˢ
        E.allowed .impersonalBearerOrder) ⊆ ⋃ s, U s := by
      rintro ⟨F, G⟩ ⟨hF, hG⟩
      exact Set.mem_iUnion.mpr (finite_neighborhood (h F hF G hG))
    obtain ⟨s, sub⟩ := (hp.prod hi).elim_directed_cover U (fun _ => isOpen_interior)
      cover (fun s t => ⟨s ∪ t, mono Finset.subset_union_left, mono Finset.subset_union_right⟩)
    exact ⟨s, sub.trans interior_subset⟩
  · rintro ⟨s, h⟩ F hF G hG
    rw [separation_iff_no_common_report]
    rintro ⟨X, f, g⟩
    exact h (a := (F, G)) ⟨hF, hG⟩ X X f g (fun _ _ => rfl)

/-- A single interaction can occur at an arbitrarily remote row. -/
def spike (j : ℕ) : Panel ℕ Bool :=
  fun i b => if i = j ∧ b = true then 1 else 0

def escaping : Extension ℕ Bool where
  allowed m := if m = .personalLogosConstrainedCorner then Set.range spike else {0}
  possible m _ := by
    by_cases h : m = .personalLogosConstrainedCorner
    · exact ⟨spike 0, by simp [h]⟩
    · exact ⟨0, by simp [h]⟩

/-- Pairwise finite separation alone does not license a fixed finite design. -/
theorem recovery_without_finite_design :
    Recovers escaping 0 ∧ ¬ ∃ s, (escaping.allowed .personalLogosConstrainedCorner ×ˢ
      escaping.allowed .impersonalBearerOrder) ⊆ DisjointOn 0 s := by
  constructor
  · rw [survivor_recovery_iff]
    intro F hF G hG
    change F ∈ Set.range spike at hF
    change G = 0 at hG
    obtain ⟨j, rfl⟩ := hF
    subst G
    refine ⟨j, _, _, ((Walk.nil (D := spike j - 0) (start := j)).step true (j+1)).step false j, ?_⟩
    simp [spike]
  · rintro ⟨s, h⟩
    let j := s.sup Prod.fst + 1
    have fits (F : Panel ℕ Bool) : Fits 0 F F := ⟨0, 0, by simp⟩
    apply h (a := (spike j, 0)) ⟨⟨j, rfl⟩, rfl⟩ _ _ (fits _) (fits _)
    intro q hq
    have lt : q.1 < j := Nat.lt_succ_of_le (Finset.le_sup (f := Prod.fst) hq)
    simp [spike, lt.ne]

/-- Each response column favors its own row over the next, cyclically. -/
def cyclicScore (x y : Fin 3) : ℤ :=
  if x = y then 1 else if x = y + 1 then -1 else 0

/-- Every four-cell test misses the separation at this error radius.
The six-cell walk has weight six against a total budget of nine halves. -/
theorem rectangles_insufficient :
    let D : Panel (Fin 3) (Fin 3) := fun i j => cyclicScore i j
    (∀ i j k l, |D i k - D j k + (D j l - D i l)| ≤ 8 * (3 / 8)) ∧
    Separates (3 / 8) D 0 := by
  intro D
  constructor
  · have check : ∀ i j k l, |cyclicScore i k - cyclicScore j k +
        (cyclicScore j l - cyclicScore i l)| ≤ 3 := by decide
    intro i j k l
    norm_num [D]
    exact_mod_cast check i j k l
  · refine ⟨0, _, _, (((Walk.nil (D := D - 0) (start := 0)).step 0 1).step 1 2).step 2 0, ?_⟩
    norm_num [D, cyclicScore]

end DDF.Reality.SourceDiscrimination
