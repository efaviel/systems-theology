import DDF.Physics.SpacetimeCausalityAndRelativity
import DDF.Groundings.PhyslibQuantumMechanicsBridge

/-!
# Q05. A lifetime between heartbeats

Could I live an entire lifetime in heaven between two heartbeats on Earth?
Paul does not know whether the person was in the body. If personal continuity
runs deeper than matter or any one clock, what would order those experiences
within the person's one history?

**My answer.** Yes as a coherent conditional possibility. Suppose God sustains
this very person through an ordered succession, with some later acts really
depending on earlier ones, and joins its end to the person's next earthly act.
Imagine making a promise there, keeping it years later, then returning here
changed by having kept it. The last act could belong to my past at the second
beat even if I could no longer narrate it. Giving me at that beat a vivid
memory of a promise never made would be a different history. A strictly
changeless eternity has no room for the making *and then* the keeping.
The proposed succession concerns a creature. It entails no clock for God.

**What Paul gives us.** In 2 Corinthians 12:1-4 he dates an event fourteen
years before the telling. That measures neither time away nor time experienced.
His twice-stated uncertainty concerns embodiment. Hearing, knowing how it
happened and having leave to repeat it come apart. The third-person account
of someone in Christ leads into Paul's restraint about what others should
credit to him (5-6), his thorn, three appeals and Christ's sufficiency in
weakness (7-10). The enduring consequence that matters to the letter can be
public while the words heard remain private. The text gives no heartbeats,
travelling distance, clock ratio or guarantee of prolonged subjective time.
A brief revelation, an embodied encounter and an alternative support remain
live readings. Silence about the words supplies no measurement of forgetting.

**What the calculation changes.** Even complete agreement on who comes back
can hide arbitrarily many intervening stages. Below, successive matching maps
carry different labels. DDF's identity is computed from their edges. With
one-to-one continuation at each step, directed ancestry totally orders each
bearer's stages, and every advancing clock agrees on that order. Even the
last label can be matched to any DDF disruption route by a suitable exit map.
That last map is a *choice*. No endpoint test supplies its warrant. In fact,
using every possible causal link for personal continuation would identify
every pair of events, even pairs that clocks in two frames order oppositely.
The relevant succession has to be more selective than causal reach. A coarse
pulse counter cannot date all the stages strictly, but arbitrarily fine
increasing clocks can assign any two positive spans to one finite chain.
This is an order model. A physical clock has further constraints.

In flat spacetime with light speed one, let T be elapsed time in the frame
of an inertial home clock, D the whole distance travelled in that frame, and
τ the traveller's elapsed proper time. For any finite polygon of causal legs,
τ² + D² ≤ T². The bound is sharp even at reunion. A two-leg turnaround
attains the frontier. Thus flying away fast has the wrong sign for gaining
decades on a resting Earth. But let the *pulse clock* do the turning and
one of its seconds can coexist with arbitrarily many seconds on the straight
clock. This requires changing the physical trajectory, not changing coordinates.
It is an ideal point-clock example, with no model of a planet or a survivable
turnaround. These calculations assign neither a location nor a metric to heaven.

Faster experience is a separate proposal. Seventy 365-day years of the same
serial activity in one second would require a factor of 2,207,520,000 at the
same resolution. For one particular finite quantum clock we bound sequential
changes of a fixed observable's *mean* using DDF's variance theorem. Applying
that clock to the journey assumes its Hamiltonian evolves in proper time
throughout, including at bends. A human episode has no established conversion
to such a change. Finally, for exact recall of every possible n-bit history,
storage, access and report must each carry at least n bits in the stated
channel. A one-bit consequence can depend on every moment and reveal no
duration. A person, a physical record, access to it and utterance are distinct.

**Open test.** One could challenge a proposed physical mechanism by specifying
the two trajectories, measuring clock contrast and variance, and requiring
the successive receipt and return of unpredictable challenges. A single
retrospective report cannot certify that sequence. The remaining theological
gap is what warrants this particular continuation and lived succession.
Neither allowing a new support nor writing a long schedule supplies that.

Primary texts checked for this study
* 2 Corinthians 12:1-10, NRSVUE
  https://www.biblegateway.com/passage/?search=2+Corinthians+12%3A1-10&version=NRSVUE
* A. Einstein (1905), On the Electrodynamics of Moving Bodies, §4, clock comparison
  https://www.fourmilab.ch/etexts/einstein/specrel/www/
* L. Mandelstam and I. Tamm (1945), The Uncertainty Relation Between Energy
  and Time in Non-Relativistic Quantum Mechanics, pp. 249-254
  https://daarb.narod.ru/mandtamm/mt-eng.pdf
-/

namespace DDF.Explorations.Q05

open Relation
open DDF.Reality.TimeCausationAndPersistence
open DDF.Physics.SpacetimeCausalityAndRelativity

noncomputable section

/-! ## Whose history, and in what order? -/

section History

variable {B : Type*}

/-- Each wire matches the current bearer descriptions to the next. Its
one-to-one character is a substantive no-split and no-merge hypothesis.
These maps need not be reversible dynamics of memories or of matter. -/
def carry (wire : ℕ → Equiv.Perm B) : ℕ → Equiv.Perm B
  | 0 => Equiv.refl _
  | i + 1 => (carry wire i).trans (wire i)

structure Stage (wire : ℕ → Equiv.Perm B) where
  index : ℕ
  label : B

variable {wire : ℕ → Equiv.Perm B}

def nextStage (s t : Stage wire) : Prop :=
  t.index = s.index + 1 ∧ wire s.index s.label = t.label

def historyOf (wire : ℕ → Equiv.Perm B) : CausalHistory (Stage wire) ℕ where
  step := nextStage
  date := Stage.index
  advances e := e.1.symm ▸ Nat.lt_succ_self _

def visit (wire : ℕ → Equiv.Perm B) (b : B) (i : ℕ) : Stage wire :=
  ⟨i, carry wire i b⟩

def source (s : Stage wire) : B := (carry wire s.index).symm s.label

theorem next_visit (b : B) (i : ℕ) :
    nextStage (visit wire b i) (visit wire b (i + 1)) := ⟨rfl, rfl⟩

theorem across (b : B) {i j : ℕ} (h : i ≤ j) :
    ReflTransGen nextStage (visit wire b i) (visit wire b j) := by
  induction j, h using Nat.le_induction with
  | base => exact .refl
  | succ j _ ih => exact ih.tail (next_visit b j)

theorem recover_stage (s : Stage wire) : visit wire (source s) s.index = s := by
  simp [visit, source]

theorem origin_of_steps (s t : Stage wire) :
    EqvGen nextStage s t ↔ source s = source t := by
  apply lineage_iff_common_origin nextStage source (fun b => visit wire b 0)
  · rintro ⟨i, b⟩ ⟨j, c⟩ ⟨rfl, rfl⟩
    simp [source, carry]
  · intro a
    have h := across (wire := wire) (source a) (Nat.zero_le a.index)
    rwa [recover_stage] at h

instance : PersistenceModel (Stage wire) ℕ where
  date := Stage.index
  identity := EqvGen.setoid nextStage
  separates := by
    intro s t forward back same
    have date : s.index = t.index := le_antisymm forward back
    have src := (origin_of_steps s t).mp same
    calc
      s = visit wire (source s) s.index := (recover_stage _).symm
      _ = visit wire (source t) t.index := by rw [date, src]
      _ = t := recover_stage _

/-- Symmetric closure alone loses direction. The directed paths recover
exactly the earlier-to-later half of each identity class in this model. -/
theorem personal_path_iff (s t : Stage wire) :
    TransGen nextStage s t ↔ SameBearer s t ∧ s.index < t.index := by
  constructor
  · intro path
    exact ⟨EqvGen.reflTransGen_le_eqvGen nextStage s t path.to_reflTransGen,
      (historyOf wire).earlier_of_ancestry path⟩
  · rintro ⟨same, earlier⟩
    have path := across (wire := wire) (source s) earlier.le
    rw [recover_stage, (origin_of_steps s t).mp same, recover_stage] at path
    rcases reflTransGen_iff_eq_or_transGen.mp path with eq | strict
    · exact (earlier.ne (congrArg Stage.index eq.symm)).elim
    · exact strict

theorem advancing_clock_iff {T : Type*} [Preorder T] (clock : Stage wire → T)
    (adv : ∀ ⦃s t⦄, nextStage s t → clock s < clock t)
    {s t : Stage wire} (same : SameBearer s t) :
    clock s < clock t ↔ TransGen nextStage s t := by
  let h : CausalHistory (Stage wire) T := ⟨nextStage, clock, fun e => adv e⟩
  refine ⟨fun lt => ?_, fun path => h.earlier_of_ancestry (s := s) (t := t) path⟩
  rcases lt_trichotomy s.index t.index with earlier | eq | later
  · exact (personal_path_iff s t).mpr ⟨same, earlier⟩
  · have e := PersistenceModel.separates (s := s) (t := t) eq.le eq.ge same
    exact (lt.ne (congrArg clock e)).elim
  · have reverse := (personal_path_iff t s).mpr ⟨(EqvGen.setoid nextStage).symm same, later⟩
    exact (lt_asymm lt (h.earlier_of_ancestry (s := t) (t := s) reverse)).elim

/-- One last relabelling makes any finite prefix agree, on *all* endpoint
identity judgements, with a chosen DDF route, including one with no interior. -/
theorem endpoint_mask (wire : ℕ → Equiv.Perm B) (n : ℕ) (route : ContinuityRoute B) :
    ∃ exit : Equiv.Perm B, ∀ b c,
      SameBearer (visit wire b 0) (⟨n, exit.symm c⟩ : Stage wire) ↔
      SameBearer (DisruptionStage.before (route := route) b) (.after c) := by
  refine ⟨(carry wire n).symm.trans route.destination, fun b c => ?_⟩
  rw [DisruptionStage.sameBearer_before_after_iff]
  change EqvGen nextStage _ _ ↔ _
  rw [origin_of_steps]
  simp [source, visit, carry, Equiv.eq_symm_apply]

/-- A clock that can only count whole pulses cannot strictly date a chain
of two or more transitions inside one pulse. -/
theorem whole_pulses (clock : Stage wire → ℕ)
    (adv : ∀ ⦃s t⦄, nextStage s t → clock s < clock t) (b : B) (n : ℕ) :
    clock (visit wire b 0) + n ≤ clock (visit wire b n) := by
  induction n with
  | zero => exact le_rfl
  | succ n ih => exact (Nat.succ_le_succ ih).trans (adv (next_visit b n))

/-- Apply this construction twice, with any two positive totals. It only
calibrates an order. It gives no reason an actual clock could run that fast. -/
theorem any_positive_span (wire : ℕ → Equiv.Perm B) {n : ℕ} (hn : 0 < n)
    {span : ℝ} (pos : 0 < span) :
    ∃ clock : Stage wire → ℝ,
      (∀ ⦃s t⦄, nextStage s t → clock s < clock t) ∧
      ∀ b, clock (visit wire b 0) = 0 ∧ clock (visit wire b n) = span := by
  have hn' : (0 : ℝ) < n := by exact_mod_cast hn
  refine ⟨fun s => (span / n) * s.index, ?_, ?_⟩
  · intro s t e
    apply mul_lt_mul_of_pos_left _ (div_pos pos hn')
    exact_mod_cast (show s.index < t.index by rw [e.1]; exact Nat.lt_succ_self _)
  · intro b
    exact ⟨by simp [visit], div_mul_cancel₀ _ hn'.ne'⟩

end History

/-! ## Why causal connectivity alone cannot be the bearer criterion -/

/-- Any two events have a common causal predecessor in full Minkowski space.
Treating bare signal reachability as a continuation edge destroys every
identity distinction under the same closure operation used above. -/
theorem cone_collapses {E : Type*} [NormedAddCommGroup E] (p q : Minkowski E) :
    EqvGen CausalFuture p q := by
  let r : Minkowski E := (min p.1 q.1 - dist p.2 q.2 - 1, p.2)
  have hd : 0 ≤ dist p.2 q.2 := dist_nonneg
  have left : CausalFuture r p := by
    rw [causalFuture_iff_time_and_le]
    simp only [r, CausalLE, dist_self]
    constructor <;> linarith only [hd, min_le_left p.1 q.1]
  have right : CausalFuture r q := by
    rw [causalFuture_iff_time_and_le]
    simp only [r, CausalLE]
    constructor <;> linarith only [hd, min_le_right p.1 q.1]
  exact .trans _ _ _ (.symm _ _ (.rel _ _ left)) (.rel _ _ right)

/-- Two legitimate clocks disagree even in sign on a pair swept together
by that indiscriminate closure. Neither event is the other's causal ancestor. -/
theorem shared_past_without_sequence :
    ∃ (p : Minkowski11) (v : ℝ), |v| < 1 ∧ EqvGen CausalFuture 0 p ∧
      0 < p.1 ∧ (boost (1 : ℝ) v p).1 < 0 ∧
      ¬ TransGen CausalFuture 0 p ∧ ¬ TransGen CausalFuture p 0 := by
  obtain ⟨p, v, hv, later, earlier, _, fwd, back, _⟩ := spacelike_time_reversal
  exact ⟨p, v, hv, cone_collapses _ _, later, earlier,
    fun path => fwd ((causal_path_iff _ _).mp path),
    fun path => back ((causal_path_iff _ _).mp path)⟩

/-! ## Timelike travel and the direction of the clock effect -/

section Geometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A nonempty finite polygon of straight future causal legs. The two
accumulators count proper time and spatial path length in a specified frame.
The leg law is the special relativistic ideal-clock postulate, in units c = 1. -/
inductive Track : Minkowski E → Minkowski E → ℝ → ℝ → Prop
  | leg {p q : Minkowski E} {τ : ℝ} (future : CausalFuture p q)
      (positive : 0 ≤ τ) (clock : τ ^ 2 = -interval p q) :
      Track p q τ ‖q.2 - p.2‖
  | join {p q r : Minkowski E} {τ σ d e : ℝ}
      (left : Track p q τ d) (right : Track q r σ e) :
      Track p r (τ + σ) (d + e)

private def pair (τ d : ℝ) : EuclideanSpace ℝ (Fin 2) := !₂[τ, d]

private theorem pair_sq (τ d : ℝ) : ‖pair τ d‖ ^ 2 = τ ^ 2 + d ^ 2 := by
  simp [EuclideanSpace.real_norm_sq_eq, Fin.sum_univ_two, pair]

private theorem pair_add (τ σ d e : ℝ) :
    pair (τ + σ) (d + e) = pair τ d + pair σ e := by
  ext i
  fin_cases i <;> rfl

variable {p q : Minkowski E} {τ d : ℝ}

private theorem Track.triangle (path : Track p q τ d) :
    ‖pair τ d‖ ≤ q.1 - p.1 := by
  induction path with
  | @leg p q τ future _ clock =>
    rw [← sq_le_sq₀ (norm_nonneg _) (sub_nonneg.mpr future.1.le), pair_sq]
    rw [interval, eta_self, Prod.snd_sub, Prod.fst_sub] at clock
    linarith only [clock]
  | @join p q r τ σ d e _ _ left right =>
    rw [pair_add]
    exact (norm_add_le _ _).trans ((add_le_add left right).trans_eq (by ring))

theorem Track.budget (path : Track p q τ d) :
    τ ^ 2 + d ^ 2 ≤ (q.1 - p.1) ^ 2 := by
  have le := path.triangle
  have sq := (sq_le_sq₀ (norm_nonneg _) ((norm_nonneg _).trans le)).mpr le
  rwa [pair_sq] at sq

theorem Track.proper_le (path : Track p q τ d) : τ ≤ q.1 - p.1 := by
  have dt := (norm_nonneg _).trans path.triangle
  nlinarith only [dt, path.budget, sq_nonneg d]

private theorem symmetric_turn {T s D : ℝ} (ht : 0 < T) (hs : 0 < s)
    (hd : 0 ≤ D) (eq : s ^ 2 + D ^ 2 = T ^ 2) :
    Track ((0, 0) : Minkowski11) (T, 0) s D := by
  let m : Minkowski11 := (T / 2, D / 2)
  have out : CausalFuture ((0, 0) : Minkowski11) m := by
    rw [causalFuture_plane]
    dsimp [m]
    constructor <;> nlinarith
  have back : CausalFuture m (T, 0) := by
    rw [causalFuture_plane]
    dsimp [m]
    constructor <;> nlinarith
  have outTime : (s / 2) ^ 2 = -interval ((0, 0) : Minkowski11) m := by
    rw [interval, eta_plane]
    simp only [Prod.fst_sub, Prod.snd_sub, m]
    nlinarith only [eq]
  have backTime : (s / 2) ^ 2 = -interval m (T, 0) := by
    rw [interval, eta_plane]
    simp only [Prod.fst_sub, Prod.snd_sub, m]
    nlinarith only [eq]
  have h := Track.join (.leg out (by positivity) outTime) (.leg back (by positivity) backTime)
  simpa [m, Real.norm_eq_abs, abs_of_nonneg hd] using h

/-- Exact existence region at reunion in one space dimension. The lower
bound on mileage is attained on the circular frontier by a symmetric turn. -/
theorem reunion_iff {T s m : ℝ} (ht : 0 < T) (hs : 0 < s) (hm : 0 ≤ m) :
    (∃ D, m ≤ D ∧ Track ((0, 0) : Minkowski11) (T, 0) s D) ↔
      s ^ 2 + m ^ 2 ≤ T ^ 2 := by
  constructor
  · rintro ⟨D, hd, path⟩
    have b := path.budget
    simp only [sub_zero] at b
    exact (add_le_add le_rfl ((sq_le_sq₀ hm (hm.trans hd)).mpr hd)).trans b
  · intro cap
    have pos : 0 ≤ T ^ 2 - s ^ 2 := by linarith only [cap, sq_nonneg m]
    refine ⟨√(T ^ 2 - s ^ 2), Real.le_sqrt_of_sq_le (by linarith only [cap]),
      symmetric_turn ht hs (Real.sqrt_nonneg _) ?_⟩
    rw [Real.sq_sqrt pos]
    ring

/-- The slow clock is the one sent out and back. No change of reference
frame is involved in the comparison at the two meetings. -/
theorem reversed_twins {L : ℝ} (h : 1 ≤ L) :
    Track ((0, 0) : Minkowski11) (L, 0) L 0 ∧
      ∃ D, 0 ≤ D ∧ Track ((0, 0) : Minkowski11) (L, 0) 1 D := by
  have pos := lt_of_lt_of_le zero_lt_one h
  exact ⟨symmetric_turn pos pos le_rfl (by ring),
    (reunion_iff pos zero_lt_one le_rfl).mpr (by nlinarith)⟩

end Geometry

/-! ## A conditional rate bound from an actual finite Hamiltonian -/

section Clock

open Constants QuantumMechanics
open DDF.Groundings.PhyslibQuantumMechanicsBridge
open DDF.Physics.QuantumStatesAndObservables

/-- Resolve each successive transition at contrast δ, allowing reversals
of the signal. The proof charges total variation, even for a clock that
ends exactly where it started. -/
private theorem sampled_change {f : ℝ → ℝ} {R τ δ : ℝ} {n : ℕ}
    (smooth : Differentiable ℝ f)
    (rate : ∀ t ∈ Set.Icc 0 τ, ‖deriv f t‖ ≤ R)
    (u : ℕ → ℝ) (ordered : Monotone u) (start : u 0 = 0) (finish : u n = τ)
    (resolved : ∀ i < n, δ ≤ |f (u (i + 1)) - f (u i)|) :
    (n : ℝ) * δ ≤ R * τ := by
  have inside (j : ℕ) (hj : j ≤ n) : u j ∈ Set.Icc 0 τ := by
    rw [← start, ← finish]
    exact ⟨ordered (Nat.zero_le _), ordered hj⟩
  calc
    _ = ∑ _i ∈ Finset.range n, δ := by simp
    _ ≤ ∑ i ∈ Finset.range n, R * (u (i + 1) - u i) := by
      refine Finset.sum_le_sum fun i hi => ?_
      have h := Finset.mem_range.mp hi
      have v := (convex_Icc (0 : ℝ) τ).norm_image_sub_le_of_norm_deriv_le
        (fun x _ => smooth x) rate (inside i h.le) (inside (i + 1) h)
      rw [Real.norm_eq_abs, Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr (ordered (Nat.le_succ i)))] at v
      exact (resolved i h).trans v
    _ = _ := by rw [← Finset.mul_sum, Finset.sum_range_sub, start, finish, sub_zero]

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [CompleteSpace H] [FiniteDimensional ℂ H] {dim : ℕ}
  {ι : Type*} [Fintype ι] [DecidableEq ι]
  {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- One fixed mean evolving in the traveller's proper time. K bounds the
product of energy and observable standard deviations. For an actual clock
the contrast, Hamiltonian, state and bound must be supplied independently.
No equality case is asserted for this joint bound. -/
theorem travelling_clock_bound {p q : Minkowski E} {τ d δ K : ℝ} {n : ℕ}
    (path : Track p q τ d) (A : FiniteTarget H dim) (b : OrthonormalBasis ι ℂ H)
    (ρ : DensityState ι) (O : H →L[ℂ] H) (hO : IsSelfAdjoint O)
    (hK : 0 ≤ K) (hδ : 0 < δ)
    (spread : ∀ t ∈ Set.Icc 0 τ, variance ρ (energy A b) *
      variance ρ (observableIn b _ (heisenberg_selfAdjoint A hO t)) ≤ K ^ 2)
    (u : ℕ → ℝ) (ordered : Monotone u) (start : u 0 = 0) (finish : u n = τ)
    (resolved : ∀ i < n, δ ≤
      |meanAt A b ρ O (u (i + 1)) - meanAt A b ρ O (u i)|) :
    ((n : ℝ) * δ * (ℏ : ℝ)) ^ 2 + (2 * K * d) ^ 2 ≤
      (2 * K * (q.1 - p.1)) ^ 2 := by
  have rate : ∀ t ∈ Set.Icc 0 τ, ‖deriv (meanAt A b ρ O) t‖ ≤ 2 * K / (ℏ : ℝ) := by
    intro t ht
    have sq := (energy_variance_bounds_rate A b ρ O hO t).trans (spread t ht)
    have le := (sq_le_sq₀ (div_nonneg (mul_nonneg ℏ_nonneg (abs_nonneg _))
      (by norm_num : (0 : ℝ) ≤ 2)) hK).mp sq
    rw [Real.norm_eq_abs, le_div_iff₀ ℏ_pos]
    linarith only [le]
  have h := sampled_change (fun t => (meanAt_hasDerivAt A b ρ O t).differentiableAt)
    rate u ordered start finish resolved
  rw [div_mul_eq_mul_div, le_div_iff₀ ℏ_pos] at h
  have left := mul_nonneg (mul_nonneg (Nat.cast_nonneg n) hδ.le) ℏ_nonneg
  calc
    _ ≤ (2 * K * τ) ^ 2 + (2 * K * d) ^ 2 :=
      add_le_add ((sq_le_sq₀ left (left.trans h)).mpr h) le_rfl
    _ = (2 * K) ^ 2 * (τ ^ 2 + d ^ 2) := by ring
    _ ≤ _ := by
      rw [mul_pow (2 * K) (q.1 - p.1)]
      exact mul_le_mul_of_nonneg_left path.budget (sq_nonneg _)

end Clock

/-! ## What can return through a narrow channel? -/

section Records

abbrev Bits (n : ℕ) := Fin n → Bool

private theorem width {m n : ℕ} (f : Bits m → Bits n) (inj : Function.Injective f) :
    m ≤ n := by
  apply (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mp
  simpa [Bits, Fintype.card_fun] using Fintype.card_le_of_injective f inj

private def resize {m n : ℕ} (x : Bits m) : Bits n :=
  fun i => if h : i.val < m then x ⟨i.val, h⟩ else false

/-- Independent binary alternatives, one deterministic channel, no side
information, and exact recovery on *all* inputs. The right side is sufficient
by padding and trimming. A specific highly regular life need not cost n bits. -/
theorem exact_report_iff (n stored accessible spoken : ℕ) :
    (∃ write : Bits n → Bits stored, ∃ access : Bits stored → Bits accessible,
      ∃ tell : Bits accessible → Bits spoken, ∃ read : Bits spoken → Bits n,
        Function.LeftInverse read (tell ∘ access ∘ write)) ↔
      n ≤ stored ∧ n ≤ accessible ∧ n ≤ spoken := by
  constructor
  · rintro ⟨write, access, tell, read, lossless⟩
    have inj := lossless.injective
    refine ⟨width write ?_, width (access ∘ write) ?_, width _ inj⟩
    · intro x y eq
      exact inj (congrArg (tell ∘ access) eq)
    · intro x y eq
      exact inj (congrArg tell eq)
  · rintro ⟨hs, ha, ht⟩
    refine ⟨resize, resize, resize, resize, ?_⟩
    intro x
    funext i
    simp [resize, i.isLt.trans_le hs, i.isLt.trans_le ha, i.isLt.trans_le ht, i.isLt]

/-- A single running bit. Every choice can affect the final consequence. -/
def parity (w : ℕ → Bool) : ℕ → Bool
  | 0 => false
  | n + 1 => Bool.xor (parity w n) (w n)

theorem every_input_matters (w : ℕ → Bool) (i n : ℕ) :
    parity (Function.update w i (!(w i))) n =
      if i < n then !(parity w n) else parity w n := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity, parity, ih]
    rcases lt_trichotomy i n with lt | eq | gt
    · rw [ite_eq_left lt, ite_eq_left (Nat.lt_succ_of_lt lt), Function.update_of_ne lt.ne']
      cases parity w n <;> cases w n <;> rfl
    · subst i
      rw [ite_eq_right (lt_irrefl n), ite_eq_left (Nat.lt_succ_self n), Function.update_self]
      cases parity w n <;> cases w n <;> rfl
    · rw [ite_eq_right gt.not_gt, ite_eq_right (not_lt.mpr gt), Function.update_of_ne gt.ne]

/-- Each possible report occurs at every positive length under this very
same update rule. There is no duration decoder from the returned bit. -/
theorem every_length (answer : Bool) (n : ℕ) :
    parity (fun i => if i = 0 then answer else false) (n + 1) = answer := by
  induction n with
  | zero => simp [parity]
  | succ n ih =>
    rw [parity, ih]
    simp

end Records

#print axioms personal_path_iff
#print axioms advancing_clock_iff
#print axioms endpoint_mask
#print axioms whole_pulses
#print axioms any_positive_span
#print axioms shared_past_without_sequence
#print axioms Track.budget
#print axioms Track.proper_le
#print axioms reunion_iff
#print axioms reversed_twins
#print axioms travelling_clock_bound
#print axioms exact_report_iff
#print axioms every_input_matters
#print axioms every_length

end

end DDF.Explorations.Q05
