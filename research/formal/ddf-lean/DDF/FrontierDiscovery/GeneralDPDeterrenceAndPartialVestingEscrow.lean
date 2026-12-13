import DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier
import DDF.FrontierDiscovery.OpenSourceGameTheoryPartialTransparency
import DDF.FrontierDiscovery.UnifiedFrontierNoveltyDiscoverySynthesis

/-!
# Private alarms, finite punishment, and partially vested collateral

The two neighboring inputs are compliance and breach. Both orientations of
privacy matter, on both alarm and silence. A punishment lasts exactly the
specified number of rounds, even if either player deviates during punishment.

For escrow, a private verifier determines the merits. Two custodians must
release the immediate tranche. Their release indicators have fixed conditional
marginals given a confirmation, with arbitrary dependence. The other tranche
requires a collective verdict. Thus custody need not be statistically
independent, while the immediate tranche is independent of consensus.
-/

namespace DDF.FrontierDiscovery.GeneralDPDeterrenceAndPartialVestingEscrow

noncomputable section

open DDF.DeepReality.RepeatedGamesForgivenessAndDeterrence (Discount Move OnePeriodRepairPPE)
open DDF.FrontierDiscovery.DifferentiallyPrivateForgivingDeterrenceFrontier

abbrev Rate := Set.Icc (0 : ℝ) 1

/-- The two rows of a finite channel, with singleton privacy in both directions. -/
structure SignalKernel (Y : Type*) [Fintype Y] (s : ℝ) where
  coop : Y → ℝ
  defect : Y → ℝ
  coop_nonneg : ∀ y, 0 ≤ coop y
  defect_nonneg : ∀ y, 0 ≤ defect y
  coop_mass : ∑ y, coop y = 1
  defect_mass : ∑ y, defect y = 1
  forward : ∀ y, defect y ≤ s * coop y
  reverse : ∀ y, coop y ≤ s * defect y

section Signals
variable {Y : Type*} [Fintype Y]

def alarmRate (p : Y → ℝ) (π : Y → Rate) : ℝ := ∑ y, p y * (π y : ℝ)

private theorem alarm_mem (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) (hm : ∑ y, p y = 1)
    (π : Y → Rate) : alarmRate p π ∈ Set.Icc 0 1 := by
  refine ⟨Finset.sum_nonneg (fun y _ => mul_nonneg (hp y) (π y).2.1), ?_⟩
  rw [← hm]
  exact Finset.sum_le_sum fun y _ => mul_le_of_le_one_right (hp y) (π y).2.2

def inducedAudit {s : ℝ} (K : SignalKernel Y s) (π : Y → Rate) : BinaryAudit :=
  ⟨⟨_, alarm_mem _ K.coop_nonneg K.coop_mass π⟩,
   ⟨_, alarm_mem _ K.defect_nonneg K.defect_mass π⟩⟩

private theorem transfer {p q : Y → ℝ} {s : ℝ} (h : ∀ y, p y ≤ s * q y)
    (w : Y → ℝ) (hw : ∀ y, 0 ≤ w y) :
    ∑ y, p y * w y ≤ s * ∑ y, q y * w y := by
  rw [Finset.mul_sum]
  exact Finset.sum_le_sum fun y _ => by
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (h y) (hw y)

private theorem silence_mass (p : Y → ℝ) (h : ∑ y, p y = 1) (π : Y → Rate) :
    ∑ y, p y * (1 - (π y : ℝ)) = 1 - alarmRate p π := by
  simp only [mul_sub, mul_one, Finset.sum_sub_distrib, h, alarmRate]

theorem induced_private {s : ℝ} (hs : 1 ≤ s) (K : SignalKernel Y s) (π : Y → Rate) :
    (inducedAudit K π).PureDP s := by
  apply (pureDP_iff _ hs).2
  have comp {p q : Y → ℝ} (hp : ∑ y, p y = 1) (hq : ∑ y, q y = 1)
      (h : ∀ y, p y ≤ s * q y) :
      1 - alarmRate p π ≤ s * (1 - alarmRate q π) := by
    rw [← silence_mass p hp, ← silence_mass q hq]
    exact transfer h _ fun y => sub_nonneg.mpr (π y).2.2
  exact ⟨transfer K.forward _ (fun y => (π y).2.1),
    transfer K.reverse _ (fun y => (π y).2.1),
    comp K.coop_mass K.defect_mass K.reverse, comp K.defect_mass K.coop_mass K.forward⟩

end Signals

/-- Any private binary audit is literally a two-output channel with a deterministic test. -/
def binaryKernel {s : ℝ} (hs : 1 ≤ s) (A : BinaryAudit) (h : A.PureDP s) :
    SignalKernel Bool s where
  coop y := if y then A.α.val else 1 - A.α.val
  defect y := if y then A.β.val else 1 - A.β.val
  coop_nonneg y := by cases y <;> simp [A.α.2.1, A.α.2.2]
  defect_nonneg y := by cases y <;> simp [A.β.2.1, A.β.2.2]
  coop_mass := by simp
  defect_mass := by simp
  forward y := by cases y <;> first | exact ((pureDP_iff _ hs).1 h).2.2.2 | exact ((pureDP_iff _ hs).1 h).1
  reverse y := by cases y <;> first | exact ((pureDP_iff _ hs).1 h).2.2.1 | exact ((pureDP_iff _ hs).1 h).2.1

def bitTest (y : Bool) : Rate := if y then 1 else 0

theorem binary_realization {s : ℝ} (hs : 1 ≤ s) (A : BinaryAudit) (h : A.PureDP s) :
    inducedAudit (binaryKernel hs A h) bitTest = A := by
  cases A
  simp [inducedAudit, alarmRate, binaryKernel, bitTest]

/-- At fixed size the upper edge is the smaller of the alarm and reverse silence bounds. -/
def pureEdge (s r : ℝ) := min (s * r) (1 - (1 - r) / s)

theorem fixed_size_edge {s : ℝ} (hs : 1 ≤ s) (r : Rate) :
    ∃ A : BinaryAudit, A.PureDP s ∧ A.α = r ∧ A.β.val = pureEdge s r ∧
      ∀ B : BinaryAudit, B.PureDP s → B.α = r → B.β.val ≤ pureEdge s r := by
  have sp : 0 < s := by linarith
  have hr := r.2
  have left : r.val ≤ s * r := by simpa using mul_le_mul_of_nonneg_right hs hr.1
  have right : r.val ≤ 1 - (1 - r.val) / s := by
    have k : 1 - r.val ≤ (1 - r.val) * s := by
      simpa [mul_comm] using mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr.2)
    have h := (div_le_iff₀ sp).2 k
    linarith
  let b := pureEdge s r
  have rb : r.val ≤ b := le_min left right
  have ub : b ≤ 1 - (1 - r.val) / s := min_le_right ..
  have b1 : b ≤ 1 := ub.trans (sub_le_self _ (div_nonneg (sub_nonneg.mpr hr.2) sp.le))
  let A : BinaryAudit := ⟨r, ⟨b, hr.1.trans rb, b1⟩⟩
  refine ⟨A, (pureDP_iff A hs).2 ⟨min_le_left .., ?_, ?_, ?_⟩, rfl, rfl, ?_⟩
  · exact rb.trans (by simpa using mul_le_mul_of_nonneg_right hs (hr.1.trans rb))
  · have h := (div_le_iff₀ sp).1 (show (1-r.val)/s ≤ 1-b by linarith)
    linarith only [h]
  · have k := mul_le_mul_of_nonneg_right hs (sub_nonneg.mpr hr.2)
    exact (sub_le_sub_left rb 1).trans (by simpa using k)
  · intro B hp he
    obtain ⟨h, _, k, _⟩ := (pureDP_iff B hs).1 hp
    rw [he] at h k
    have k' : (1-r.val)/s ≤ 1-B.β.val := (div_le_iff₀ sp).2 (by linarith only [k])
    exact le_min h (by linarith only [k'])

universe u

/-- The upper bound holds at every finite alphabet. A single Bool test realizes
every nonnegative gain up to the endpoint, including the endpoint itself. -/
theorem binary_alarm_optimal_among_finite_dp_signals (G : TrustGame) {s : ℝ} (hs : 1 ≤ s)
    (a : Rate) :
    (∀ (Y : Type u) [Fintype Y] (K : SignalKernel Y s) (π : Y → Rate),
      alarmRate K.coop π ≤ a → (inducedAudit K π).capacity G ≤
        (cappedResponse s hs a).capacity G) ∧
    ∃ K : SignalKernel Bool s, alarmRate K.coop bitTest ≤ a ∧
      ∀ g : ℝ, OnePeriodRepairPPE (auditedGame G (inducedAudit K bitTest) g) ↔
        g ≤ G.discount.rate * (G.R - G.P) * (s - 1) * optimalAlarm s a /
          (1 + G.discount.rate * optimalAlarm s a) := by
  refine ⟨fun _ _ K π hc => capacity_le_cappedResponse G _ hs a (induced_private hs K π) hc, ?_⟩
  let A := cappedResponse s hs a
  have hp := cappedResponse_private hs a
  refine ⟨binaryKernel hs A hp, ?_, ?_⟩
  · change (inducedAudit (binaryKernel hs A hp) bitTest).α.val ≤ _
    rw [binary_realization]
    exact min_le_left ..
  · intro g
    rw [binary_realization]
    exact cappedResponse_ppe_iff ..

/-- Nonnegative sustainable gains form a closed interval even when the designer
may choose the finite alphabet as well as the public punishment lottery. -/
theorem finite_signal_gain_interval (G : TrustGame) {s : ℝ} (hs : 1 ≤ s) (a : Rate) (g : ℝ) :
    (0 ≤ g ∧ ∃ (Y : Type) (_ : Fintype Y) (K : SignalKernel Y s) (π : Y → Rate),
      alarmRate K.coop π ≤ a ∧ OnePeriodRepairPPE (auditedGame G (inducedAudit K π) g)) ↔
    g ∈ Set.Icc 0 (G.discount.rate * (G.R-G.P) * (s-1) * optimalAlarm s a /
      (1+G.discount.rate * optimalAlarm s a)) := by
  obtain ⟨upper, Kb, cap, realize⟩ := binary_alarm_optimal_among_finite_dp_signals.{0} G hs a
  constructor
  · rintro ⟨hg,Y,inst,K,π,hc,he⟩
    exact ⟨hg, (((ppe_iff_le_capacity ..).1 he).trans (upper Y K π hc)).trans_eq
      (cappedResponse_capacity hs a G)⟩
  · rintro ⟨hg,hle⟩
    exact ⟨hg,Bool,inferInstance,Kb,bitTest,cap,(realize g).2 hle⟩

/-- Discounted weight of the T future punishment rounds. -/
def weight (d : Discount) (T : ℕ) := d.rate * (1 - d.rate ^ T) / (1 - d.rate)

private theorem weight_nonneg (d : Discount) (T : ℕ) : 0 ≤ weight d T :=
  div_nonneg (mul_nonneg d.pos.le (sub_nonneg.mpr (pow_le_one₀ d.pos.le d.lt_one.le)))
    (sub_nonneg.mpr d.lt_one.le)

def capacity (w gap r b : ℝ) := w * gap * (b - r) / (1 + w * r)

private theorem denom {w r : ℝ} (hw : 0 ≤ w) (hr : 0 ≤ r) : 0 < 1 + w * r :=
  add_pos_of_pos_of_nonneg zero_lt_one (mul_nonneg hw hr)

/-- Values in excess of the constant punishment payoff stream. State zero is
trust. State i pays zero for i rounds before restoring trust. -/
def continuation (G : TrustGame) (T : ℕ) (r : ℝ) (i : ℕ) :=
  G.discount.rate ^ i * ((G.R - G.P) /
    ((1 - G.discount.rate) * (1 + weight G.discount T * r)))

private def mix (p x y : ℝ) := p * x + (1 - p) * y

private theorem mix_le {p x y X Y : ℝ} (hp : p ∈ Set.Icc 0 1) (hx : x ≤ X) (hy : y ≤ Y) :
    mix p x y ≤ mix p X Y :=
  add_le_add (mul_le_mul_of_nonneg_left hx hp.1)
    (mul_le_mul_of_nonneg_left hy (sub_nonneg.mpr hp.2))

/-- A behavioral deviation tree can condition on its own move and the public
alarm. Stopping means following the prescribed strategy thereafter. -/
inductive Deviation where
  | stop
  | act (breach : Rate) (next : Bool → Bool → Deviation)

private def advance (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) (p : Rate)
    (f : Bool → Bool → ℕ → ℝ) : ℕ → ℝ
  | 0 => mix p (G.R-G.P+g + G.discount.rate * mix A.β (f true true T) (f true false 0))
      (G.R-G.P + G.discount.rate * mix A.α (f false true T) (f false false 0))
  | i+1 => mix p (G.alternative-G.P + G.discount.rate * f true false i)
      (G.discount.rate * f false false i)

def deviationValue (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) :
    Deviation → ℕ → ℝ
  | .stop, i => continuation G T A.α i
  | .act p f, i => advance G T A g p (fun v z => deviationValue G T A g (f v z)) i

/-- No finite behavioral deviation is profitable from any countdown state.
Every finite truncation of a history-dependent deviation is such a tree. -/
def FiniteRepair (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) :=
  ∀ (tree : Deviation) (i : ℕ), deviationValue G T A g tree i ≤ continuation G T A.α i

private theorem trust_bellman (G : TrustGame) (T : ℕ) (A : BinaryAudit) :
    let V := continuation G T A.α
    (G.R - G.P + G.discount.rate * mix A.α (V T) (V 0) = V 0) ∧
    (V 0 - (G.R - G.P + G.discount.rate * mix A.β (V T) (V 0)) =
      capacity (weight G.discount T) (G.R - G.P) A.α A.β) := by
  have h₁ := (denom (weight_nonneg G.discount T) A.α.2.1).ne'
  have h₂ := (sub_pos.mpr G.discount.lt_one).ne'
  dsimp only
  unfold continuation mix capacity
  simp only [pow_zero, one_mul]
  have hw : weight G.discount T * (1 - G.discount.rate) =
      G.discount.rate * (1 - G.discount.rate ^ T) := div_mul_cancel₀ _ h₂
  constructor <;> field_simp [h₁, h₂] <;> grind only

theorem finite_repair_iff (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) :
    FiniteRepair G T A g ↔
      g ≤ capacity (weight G.discount T) (G.R - G.P) A.α A.β := by
  let V := continuation G T A.α
  obtain ⟨hc, hb⟩ := trust_bellman G T A
  constructor
  · intro h
    have k := h (.act 1 (fun _ _ => .stop)) 0
    simp only [deviationValue, advance, Set.Icc.coe_one, mix, one_mul, sub_self, zero_mul, add_zero] at k
    dsimp [mix] at hb
    linarith only [k, hb]
  · intro hg tree
    induction tree with
    | stop => exact fun _ => le_rfl
    | act p f ih =>
      intro i
      cases i with
      | zero =>
        have h (v : Bool) (z : Rate) := mix_le z.2 (ih v true T) (ih v false 0)
        have htrue := mul_le_mul_of_nonneg_left (h true A.β) G.discount.pos.le
        have hfalse := mul_le_mul_of_nonneg_left (h false A.α) G.discount.pos.le
        simp only [deviationValue, advance]
        calc
          _ ≤ mix p (V 0) (V 0) := mix_le p.2
            (by dsimp only [V]; linarith only [hg, hb, htrue])
            (by dsimp only [V]; linarith only [hc, hfalse])
          _ = V 0 := by unfold mix; ring
      | succ i =>
        have step : G.discount.rate * V i = V (i+1) := by
          simp [V, continuation, pow_succ]; ring
        have h v := (mul_le_mul_of_nonneg_left (ih v false i) G.discount.pos.le).trans_eq step
        exact (mix_le p.2 (by linarith only [h true, G.punishment_nash] :
          G.alternative - G.P + _ ≤ V (i+1)) (h false)).trans_eq (by unfold mix; ring)

private theorem mix_const (p x : ℝ) : mix p x x = x := by unfold mix; ring

private theorem advance_mono (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) (p : Rate)
    {f j : Bool → Bool → ℕ → ℝ} (h : ∀ b z i, f b z i ≤ j b z i) (i : ℕ) :
    advance G T A g p f i ≤ advance G T A g p j i := by
  cases i with
  | zero =>
    apply mix_le p.2 <;> apply add_le_add_right <;>
      apply mul_le_mul_of_nonneg_left _ G.discount.pos.le
    · exact mix_le A.β.2 (h ..) (h ..)
    · exact mix_le A.α.2 (h ..) (h ..)
  | succ i =>
    apply mix_le p.2
    · exact add_le_add_right (mul_le_mul_of_nonneg_left (h ..) G.discount.pos.le) _
    · exact mul_le_mul_of_nonneg_left (h ..) G.discount.pos.le

private theorem advance_shift (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) (p : Rate)
    (f : Bool → Bool → ℕ → ℝ) (c : ℝ) (i : ℕ) :
    advance G T A g p (fun b z j => f b z j+c) i =
      advance G T A g p f i + G.discount.rate*c := by
  cases i <;> unfold advance mix <;> ring

abbrev History := List (Bool × Bool)
abbrev Behavior := History → ℕ → Rate

/-- Actual discounted cash flow over k periods, with zero terminal payoff.
Each continuation sees its own move and the realized public signal. -/
def payments (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) (σ : Behavior) :
    ℕ → History → ℕ → ℝ
  | 0, _, _ => 0
  | k+1, h, i => advance G T A g (σ h i)
      (fun b z j => payments G T A g σ k ((b,z)::h) j) i

private theorem mix_abs_le (p : Rate) {x y C : ℝ} (hx : |x| ≤ C) (hy : |y| ≤ C) :
    |mix p x y| ≤ C := by
  obtain ⟨x₁,x₂⟩ := abs_le.mp hx
  obtain ⟨y₁,y₂⟩ := abs_le.mp hy
  exact abs_le.mpr ⟨(mix_const p (-C)).symm.trans_le (mix_le p.2 x₁ y₁),
    (mix_le p.2 x₂ y₂).trans_eq (mix_const p C)⟩

private theorem payments_converge (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ)
    (σ : Behavior) (h : History) (i : ℕ) :
    ∃ L, Filter.Tendsto (fun k => payments G T A g σ k h i) Filter.atTop (nhds L) := by
  let C := |G.R-G.P| + |g| + |G.alternative-G.P|
  let f := payments G T A g σ
  have bound (k : ℕ) : ∀ h i, |f k h i - f (k+1) h i| ≤ C * G.discount.rate ^ k := by
    induction k with
    | zero =>
      intro h i
      simp only [f, payments, zero_sub, abs_neg, pow_zero, mul_one]
      cases i with
      | zero =>
        simp only [advance, mix_const, mul_zero, add_zero]
        exact mix_abs_le _ ((abs_add_le ..).trans (le_add_of_nonneg_right (abs_nonneg _)))
          (by dsimp [C]; linarith [abs_nonneg g, abs_nonneg (G.alternative-G.P)])
      | succ i =>
        simp only [advance, mul_zero, add_zero]
        exact mix_abs_le _ (by dsimp [C]; linarith [abs_nonneg (G.R-G.P), abs_nonneg g])
          (by rw [abs_zero]; dsimp [C]; positivity)
    | succ k ih =>
      intro h i
      let c := C * G.discount.rate ^ k
      let F := fun b z j => f k ((b,z)::h) j
      let J := fun b z j => f (k+1) ((b,z)::h) j
      have bnd (b z : Bool) (j : ℕ) : |F b z j - J b z j| ≤ c := ih _ _
      have cmp (X Y : Bool → Bool → ℕ → ℝ) (hxy : ∀ b z j, X b z j ≤ Y b z j+c) :=
        (advance_mono G T A g (σ h i) hxy i).trans_eq (advance_shift G T A g (σ h i) Y c i)
      have up := cmp F J (fun b z j => by linarith only [(abs_le.mp (bnd b z j)).2])
      have lo := cmp J F (fun b z j => by linarith only [(abs_le.mp (bnd b z j)).1])
      change |advance G T A g (σ h i) F i - advance G T A g (σ h i) J i| ≤ _
      rw [pow_succ]
      dsimp only [c] at lo up
      exact abs_le.mpr ⟨by linarith only [lo], by linarith only [up]⟩
  apply cauchySeq_tendsto_of_complete
  apply cauchySeq_of_le_geometric G.discount.rate C G.discount.lt_one
  intro k
  exact (Real.dist_eq ..).trans_le (bound k h i)

/-- Following the prescribed strategy realizes the continuation used to price
deviations, including after every off-path punishment history. -/
theorem prescribed_receipts (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) (h : History)
    (i : ℕ) : Filter.Tendsto (fun k => payments G T A g (fun _ _ => 0) k h i)
      Filter.atTop (nhds (continuation G T A.α i)) := by
  let V := continuation G T A.α
  let f := payments G T A g (fun _ _ => 0)
  have vmax : 0 ≤ V 0 := by
    simp only [V, continuation, pow_zero, one_mul]
    exact div_nonneg (sub_nonneg.mpr G.punishment_lt_reward.le)
      (mul_nonneg (sub_nonneg.mpr G.discount.lt_one.le) (denom (weight_nonneg ..) A.α.2.1).le)
  have shape (j : ℕ) : V j = G.discount.rate^j * V 0 := by simp [V, continuation]
  have eq (j : ℕ) : advance G T A g 0 (fun _ _ => V) j = V j := by
    cases j with
    | zero => simpa only [advance, mix, Set.Icc.coe_zero, zero_mul, sub_zero, one_mul, zero_add]
                using (trust_bellman G T A).1
    | succ j => simp [advance, mix, V, continuation, pow_succ]; ring
  have bound (k : ℕ) : ∀ h j, |f k h j - V j| ≤ G.discount.rate^k * V 0 := by
    induction k with
    | zero =>
      intro h j
      have hj : 0 ≤ V j := (shape j) ▸ mul_nonneg (pow_nonneg G.discount.pos.le _) vmax
      simp only [f, payments, zero_sub, abs_neg, abs_of_nonneg hj, pow_zero, one_mul]
      rw [shape j]
      exact mul_le_of_le_one_left vmax (pow_le_one₀ G.discount.pos.le G.discount.lt_one.le)
    | succ k ih =>
      intro h j
      let c := G.discount.rate^k * V 0
      let F := fun b z l => f k ((b,z)::h) l
      have bnd (b z : Bool) (l : ℕ) : |F b z l - V l| ≤ c := ih _ _
      have lo := (advance_mono G T A g 0 (f := fun _ _ => V)
        (j := fun b z l => F b z l+c)
        (fun b z l => by linarith only [(abs_le.mp (bnd b z l)).1]) j).trans_eq
        (advance_shift G T A g 0 F c j)
      have up := (advance_mono G T A g 0 (f := F) (j := fun _ _ l => V l+c)
        (fun b z l => by linarith only [(abs_le.mp (bnd b z l)).2]) j).trans_eq
        (advance_shift G T A g 0 (fun _ _ => V) c j)
      rw [eq] at lo up
      change |advance G T A g 0 F j - V j| ≤ _
      rw [pow_succ]
      dsimp only [c] at lo up
      exact abs_le.mpr ⟨by linarith only [lo], by linarith only [up]⟩
  apply tendsto_iff_dist_tendsto_zero.2
  apply squeeze_zero (fun _ => dist_nonneg) (fun k => (Real.dist_eq ..).trans_le (bound k h i))
  simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one G.discount.pos.le G.discount.lt_one).mul_const (V 0)

/-- Sequential rationality against finite deviations and arbitrary infinite
behavioral strategies. Infinite payoffs are limits of actual discounted receipts. -/
def RepairEquilibrium (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) :=
  FiniteRepair G T A g ∧ ∀ (σ : Behavior) h i, ∃ L : ℝ,
    Filter.Tendsto (fun k => payments G T A g σ k h i) Filter.atTop (nhds L) ∧
    L ≤ continuation G T A.α i

theorem repair_equilibrium_iff (G : TrustGame) (T : ℕ) (A : BinaryAudit) (g : ℝ) :
    RepairEquilibrium G T A g ↔ g ≤ capacity (weight G.discount T) (G.R-G.P) A.α A.β := by
  refine ⟨fun h => (finite_repair_iff ..).1 h.1, fun hg => ?_⟩
  have finite := (finite_repair_iff ..).2 hg
  refine ⟨finite, fun σ h i => ?_⟩
  obtain ⟨L,lim⟩ := payments_converge G T A g σ h i
  refine ⟨L,lim,le_of_tendsto' lim ?_⟩
  have bound (k : ℕ) : ∀ h i, payments G T A g σ k h i ≤ continuation G T A.α i := by
    induction k with
    | zero =>
      intro h i
      exact mul_nonneg (pow_nonneg G.discount.pos.le i)
        (div_nonneg (sub_nonneg.mpr G.punishment_lt_reward.le)
          (mul_nonneg (sub_nonneg.mpr G.discount.lt_one.le) (denom (weight_nonneg ..) A.α.2.1).le))
    | succ k ih =>
      intro h i
      exact (advance_mono G T A g (σ h i) (fun b z j => ih ((b,z)::h) j) i).trans
        (finite (.act (σ h i) (fun _ _ => .stop)) i)
  exact fun k => bound k h i

/-- Singleton and complement inequalities, in both orientations. -/
def ApproxPrivate (s e : ℝ) (A : BinaryAudit) :=
  A.β.val ≤ s * A.α + e ∧ A.α.val ≤ s * A.β + e ∧
  1 - A.α.val ≤ s * (1 - A.β.val) + e ∧ 1 - A.β.val ≤ s * (1 - A.α.val) + e

/-- For a public bit these four tests characterize approximate privacy on
every observable event, including the empty and certain events. -/
theorem approximate_event_privacy_iff (A : BinaryAudit) {s e : ℝ} (hs : 1 ≤ s) (he : 0 ≤ e) :
    DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure.DifferentiallyPrivate
      (· ≠ ·) A.eventLaw (Real.log s) e ↔ ApproxPrivate s e A := by
  classical
  unfold DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure.DifferentiallyPrivate
  rw [Real.exp_log (zero_lt_one.trans_le hs)]
  constructor
  · intro h
    exact ⟨by simpa [BinaryAudit.eventLaw] using h .defect .cooperate {true} (by decide),
      by simpa [BinaryAudit.eventLaw] using h .cooperate .defect {true} (by decide),
      by simpa [BinaryAudit.eventLaw] using h .cooperate .defect {false} (by decide),
      by simpa [BinaryAudit.eventLaw] using h .defect .cooperate {false} (by decide)⟩
  · rintro ⟨a,b,c,d⟩ i j E hij
    cases i <;> cases j <;> try exact (hij rfl).elim
    all_goals
      by_cases ht : true ∈ E <;> by_cases hf : false ∈ E <;>
        simp [BinaryAudit.eventLaw, ht, hf] <;> linarith

def crossing (s e a : ℝ) := min a ((1 - e) / (s + 1))

/-- On the rising privacy edge the normalized gain has derivative of the
same sign as `s - 1 - w * e`. Past the crossing the numerator decreases and
the denominator increases. The two candidates include all boundary cases. -/
def frontier (w gap s e a : ℝ) :=
  let x := crossing s e a
  max (capacity w gap 0 e) (capacity w gap x (s * x + e))

private theorem rising_audit {s e r : ℝ} (hs : 1 ≤ s) (he : e ∈ Set.Icc 0 1)
    (hr : 0 ≤ r) (hx : r ≤ (1 - e) / (s + 1)) :
    ∃ A : BinaryAudit, A.α.val = r ∧ A.β.val = s * r + e ∧ ApproxPrivate s e A := by
  have cross := (le_div_iff₀ (by linarith : 0 < s+1)).1 hx
  have inc : r ≤ s*r+e := by
    linarith [he.1, mul_le_mul_of_nonneg_right hs hr]
  have bound : s*r+e ≤ 1-r := by linarith only [cross]
  let A : BinaryAudit := ⟨⟨r, hr, by linarith⟩, ⟨s*r+e, by linarith, by linarith⟩⟩
  refine ⟨A, rfl, rfl, le_rfl, ?_, ?_, ?_⟩
  · change r ≤ s*(s*r+e)+e
    linarith [he.1, mul_le_mul_of_nonneg_right hs (hr.trans inc)]
  · change 1-r ≤ s*(1-(s*r+e))+e
    nlinarith only [mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr bound)]
  · change 1-(s*r+e) ≤ s*(1-r)+e
    linarith [he.1, mul_le_mul_of_nonneg_right hs (show 0 ≤ 1-r by linarith)]

private theorem capacity_bound {w gap s e a : ℝ} (hw : 0 ≤ w) (hg : 0 ≤ gap) (hs : 1 ≤ s)
    (he : e ∈ Set.Icc 0 1) (ha : 0 ≤ a) (A : BinaryAudit) (hp : ApproxPrivate s e A)
    (hc : A.α.val ≤ a) : capacity w gap A.α A.β ≤ frontier w gap s e a := by
  let x := crossing s e a
  let F := frontier w gap s e a
  have hsp : 0 < s+1 := by linarith
  have hx : 0 ≤ x := le_min ha (div_nonneg (sub_nonneg.mpr he.2) hsp.le)
  have hwg := mul_nonneg hw hg
  have zeroEnd : w*gap*e ≤ F := by
    have k : capacity w gap 0 e ≤ F := le_max_left ..
    simpa only [capacity, sub_zero, mul_zero, add_zero, div_one] using k
  have otherEnd : w*gap*(s*x+e-x) ≤ F*(1+w*x) :=
    (div_le_iff₀ (denom hw hx)).1 (le_max_right .. : capacity w gap x (s*x+e) ≤ F)
  have hF : 0 ≤ F := (mul_nonneg hwg he.1).trans zeroEnd
  apply (div_le_iff₀ (denom hw A.α.2.1)).2
  by_cases small : A.α.val ≤ x
  · have endGap := mul_le_mul_of_nonneg_left (sub_le_sub_right hp.1 A.α.val) hwg
    by_cases slope : w*gap*(s-1) ≤ F*w
    · nlinarith only [endGap, zeroEnd, mul_le_mul_of_nonneg_right slope A.α.2.1]
    · have h := mul_nonneg (sub_nonneg.mpr (le_of_not_ge slope)) (sub_nonneg.mpr small)
      nlinarith only [h, otherEnd, endGap]
  · have xr : x ≤ A.α.val := le_of_not_ge small
    have eqx : x = (1-e)/(s+1) := by
      apply min_eq_right
      by_contra! h
      exact small ((show x = a from min_eq_left h.le) ▸ hc)
    have eq : x*(s+1) = 1-e := (eq_div_iff hsp.ne').1 eqx
    have hgap : A.β.val - A.α.val ≤ s*x+e-x := by
      apply le_of_mul_le_mul_left (a := s) _ (by linarith : 0 < s)
      nlinarith only [hp.2.2.1, mul_nonneg (sub_nonneg.mpr hs) (sub_nonneg.mpr xr),
        congrArg (fun t : ℝ => s*t) eq, eq]
    exact (mul_le_mul_of_nonneg_left hgap hwg).trans (otherEnd.trans
      (mul_le_mul_of_nonneg_left (by linarith only [mul_le_mul_of_nonneg_left xr hw]) hF))

/-- Exact incentive interval for a positive countdown. The cap and both privacy
budgets include their endpoints. Either candidate in the maximum is realizable. -/
theorem t_round_approx_dp_deterrence_frontier (G : TrustGame) {T : ℕ} (_hT : 1 ≤ T)
    {s : ℝ} (hs : 1 ≤ s) (e a : Rate) (g : ℝ) :
    (∃ A : BinaryAudit, ApproxPrivate s e A ∧ A.α.val ≤ a ∧ RepairEquilibrium G T A g) ↔
      g ≤ frontier (weight G.discount T) (G.R-G.P) s e a := by
  constructor
  · rintro ⟨A, hp, hc, h⟩
    exact ((repair_equilibrium_iff ..).1 h).trans (capacity_bound (weight_nonneg ..)
      (sub_nonneg.mpr G.punishment_lt_reward.le) hs e.2 a.2.1 A hp hc)
  · intro h
    have hc := div_nonneg (sub_nonneg.mpr e.2.2) (show 0 ≤ s+1 by linarith)
    let x := crossing s e a
    have build (r : ℝ) (hr : 0 ≤ r) (hcap : r ≤ a) (hx : r ≤ (1-e.val)/(s+1))
        (hg : g ≤ capacity (weight G.discount T) (G.R-G.P) r (s*r+e)) :
        ∃ A : BinaryAudit, ApproxPrivate s e A ∧ A.α.val ≤ a ∧ RepairEquilibrium G T A g := by
      obtain ⟨A, h₁, h₂, hp⟩ := rising_audit hs e.2 hr hx
      exact ⟨A, hp, h₁.trans_le hcap, (repair_equilibrium_iff ..).2 (by rwa [h₁,h₂])⟩
    rcases le_max_iff.mp h with h | h
    · exact build 0 le_rfl a.2.1 hc (by simpa using h)
    · exact build x (le_min a.2.1 hc) (min_le_left ..) (min_le_right ..) h

/-- An additive allowance above one is equivalent to one for any public bit. -/
theorem clip_allowance {s e : ℝ} (hs : 1 ≤ s) (A : BinaryAudit) (h : ApproxPrivate s e A) :
    ApproxPrivate s (min 1 e) A := by
  rcases le_total e 1 with he | he
  · rwa [min_eq_right he]
  · rw [min_eq_left he]
    have sp := zero_le_one.trans hs
    refine ⟨?_,?_,?_,?_⟩
    · linarith only [A.β.2.2, mul_nonneg sp A.α.2.1]
    · linarith only [A.α.2.2, mul_nonneg sp A.β.2.1]
    · linarith only [A.α.2.1, mul_nonneg sp (sub_nonneg.mpr A.β.2.2)]
    · linarith only [A.β.2.1, mul_nonneg sp (sub_nonneg.mpr A.α.2.2)]

theorem one_round_pure_recovery (G : TrustGame) {s : ℝ} (hs : 1 ≤ s) (a : Rate) :
    frontier (weight G.discount 1) (G.R-G.P) s 0 a = (cappedResponse s hs a).capacity G := by
  have hd := (sub_pos.mpr G.discount.lt_one).ne'
  have hw : weight G.discount 1 = G.discount.rate := by simp [weight, hd]
  have hr : 0 ≤ optimalAlarm s a := le_min a.2.1 (div_nonneg zero_le_one (by linarith))
  rw [hw, cappedResponse_capacity]
  simp only [frontier, crossing, sub_zero, capacity, mul_zero, add_zero, div_one, optimalAlarm]
  unfold optimalAlarm at hr
  rw [max_eq_right]
  · ring
  · apply div_nonneg _ (denom G.discount.pos.le hr).le
    exact mul_nonneg (mul_nonneg G.discount.pos.le (sub_nonneg.mpr G.punishment_lt_reward.le))
      (by linarith only [mul_le_mul_of_nonneg_right hs hr])

section Composition

open MeasureTheory DDF.DeepReality.DifferentialPrivacyAndConfidentDisclosure

/-- A nonempty transcript with k additional independent draws. -/
def Transcript (α : Type u) : ℕ → Type u
  | 0 => α
  | k+1 => α × Transcript α k

instance transcriptSpace {α : Type u} [MeasurableSpace α] (k : ℕ) :
    MeasurableSpace (Transcript α k) := by
  induction k with
  | zero => exact ‹MeasurableSpace α›
  | succ k ih => exact @MeasurableSpace.prod α (Transcript α k) ‹MeasurableSpace α› ih

def auditTape {α : Type u} [MeasurableSpace α] (M : Release Move α) :
    (k : ℕ) → Release Move (Transcript α k)
  | 0 => M
  | k+1 => independentPair M (auditTape M k)

theorem auditTape_private {α : Type u} [MeasurableSpace α] {M : Release Move α} {ε e : ℝ}
    (hp : DifferentiallyPrivate (· ≠ ·) (eventProbability M) ε e) (k : ℕ) :
    DifferentiallyPrivate (· ≠ ·) (eventProbability (auditTape M k))
      (((k : ℝ)+1)*ε) (((k : ℝ)+1)*e) := by
  induction k with
  | zero =>
    change DifferentiallyPrivate (· ≠ ·) (eventProbability M) (((0:ℝ)+1)*ε) (((0:ℝ)+1)*e)
    simpa only [zero_add, one_mul] using hp
  | succ k ih =>
    have h := basicSequentialComposition hp ih
    have f (z : ℝ) : (((k+1 : ℕ) : ℝ)+1)*z = z+((k : ℝ)+1)*z := by push_cast; ring
    rw [f, f]
    exact h

def eventAudit {α : Type*} [MeasurableSpace α] (M : Release Move α) (E : Event α) :
    BinaryAudit :=
  ⟨⟨eventProbability M .cooperate E, measureReal_nonneg, measureReal_le_one⟩,
   ⟨eventProbability M .defect E, measureReal_nonneg, measureReal_le_one⟩⟩

private theorem eventAudit_private {α : Type*} [MeasurableSpace α] {M : Release Move α}
    {ε e : ℝ} (hp : DifferentiallyPrivate (· ≠ ·) (eventProbability M) ε e) (E : Event α) :
    ApproxPrivate (Real.exp ε) e (eventAudit M E) := by
  have comp (i j : Move) (hne : i ≠ j) := hp i j ⟨E.valᶜ, E.2.compl⟩ hne
  simp only [eventProbability, measureReal_compl E.2, probReal_univ] at comp
  exact ⟨hp _ _ E (by decide), hp _ _ E (by decide), comp _ _ (by decide), comp _ _ (by decide)⟩

/-- A transcript event inherits the composed budget. The optimum is over all
audits with that budget, so a particular repeated release need only obey the bound. -/
theorem composed_audit_deterrence_bound {α : Type u} [MeasurableSpace α] {M : Release Move α}
    {ε e : ℝ} (hp : DifferentiallyPrivate (· ≠ ·) (eventProbability M) ε e)
    (k : ℕ) (E : Event (Transcript α k)) (G : TrustGame) (T : ℕ) (a : Rate)
    (hε : 0 ≤ ε) (he : 0 ≤ e)
    (hc : (eventAudit (auditTape M k) E).α.val ≤ a) :
    let A := eventAudit (auditTape M k) E
    capacity (weight G.discount T) (G.R-G.P) A.α A.β ≤
      frontier (weight G.discount T) (G.R-G.P) (Real.exp (((k : ℝ)+1)*ε)) (min 1 (((k : ℝ)+1)*e)) a := by
  have hs : 1 ≤ Real.exp (((k : ℝ)+1)*ε) := Real.one_le_exp (by positivity)
  exact capacity_bound (weight_nonneg ..) (sub_nonneg.mpr G.punishment_lt_reward.le)
    hs ⟨le_min zero_le_one (by positivity), min_le_left ..⟩ a.2.1 _
    (clip_allowance hs _ (eventAudit_private (auditTape_private hp k) E)) hc

end Composition

section Escrow

open DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility
open DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing
open DDF.FrontierDiscovery.OpenSourceGameTheoryPartialTransparency (Coupling leastOverlap)
open DDF.FrontierDiscovery.UnifiedFrontierNoveltyDiscoverySynthesis (vested)

/-- A binary symmetric merits verifier confirms a genuine report with
probability q and a fabricated report with probability 1-q. -/
def meritsAudit (e : Environment) : BinaryAudit :=
  ⟨⟨1-e.q, sub_nonneg.mpr e.atMostOne, sub_le_self _ (accuracy_pos e).le⟩,
   ⟨e.q, (accuracy_pos e).le, e.atMostOne⟩⟩

theorem merits_private_iff (e : Environment) {s : ℝ} (hs : 1 ≤ s) :
    (meritsAudit e).PureDP s ↔ e.q ≤ s / (1+s) := by
  rw [pureDP_iff _ hs, le_div_iff₀ (by linarith : 0 < 1+s)]
  change (e.q ≤ s*(1-e.q) ∧ 1-e.q ≤ s*e.q ∧
    1-(1-e.q) ≤ s*(1-e.q) ∧ 1-e.q ≤ s*(1-(1-e.q))) ↔ _
  have rev : 1-e.q ≤ s*e.q := by
    linarith only [e.informative, mul_le_mul_of_nonneg_right hs (accuracy_pos e).le]
  simp only [sub_sub_cancel]
  constructor
  · intro h
    linarith only [h.1]
  · intro h
    have k : e.q ≤ s*(1-e.q) := by linarith only [h]
    exact ⟨k, rev, k, rev⟩

/-- Conditional expected award at a configuration. Only the second tranche
waits for consensus. Conditional marginals are fixed across report types. -/
def partialAward {n : ℕ} {S M : Type*} (C : Config n S M) (e : Environment)
    (v : Rate) {p : Rate} (c : Coupling p) :=
  v.val * c.both * balancedAward e + vested C ((1-v.val)*balancedAward e)

def overlapFloor (p : Rate) := max 0 (2*p.val-1)

def worstMargin (e : Environment) (p v : Rate) :=
  e.q * (v.val * overlapFloor p * balancedAward e) - e.R

private theorem escrow_bounds {n : ℕ} {S M : Type*} (C : Config n S M) (e : Environment)
    (v : Rate) {p : Rate} (c : Coupling p) :
    v.val * overlapFloor p * balancedAward e ≤ partialAward C e v c ∧
    partialAward C e v c ≤ balancedAward e := by
  have hl : overlapFloor p ≤ c.both :=
    max_le c.both_nonneg (by linarith only [c.neither_nonneg])
  have hB := (balancedAward_pos e).le
  have low := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hl v.2.1) hB
  have high := mul_le_mul_of_nonneg_right (mul_le_of_le_one_right v.2.1
    (c.both_le.trans p.2.2)) hB
  have remnant := mul_nonneg (sub_nonneg.mpr v.2.2) hB
  unfold partialAward vested
  split <;> constructor <;> linarith

def RobustEscrow {n : ℕ} {S M : Type*} (P : Protocol n S M) (e : Environment)
    (p v : Rate) (m : ℝ) :=
  ∀ (c : Coupling p) x (r : Run P), r.state 0 = initial P x → Admissible P r →
    ∃ start, ∀ t ≥ start, GuaranteesMargin e (partialAward (r.state t) e v c) m

/-- One concrete coupling works against all vesting fractions simultaneously.
On the selected fair execution the shortfall persists at every time. -/
theorem worst_escrow_run {n : ℕ} {S M : Type*} (P : Protocol n S M) (hn : 2 ≤ n)
    (ha : Agreement P) (hv : Validity P) (e : Environment) (p : Rate) :
    ∃ (x : Fin n → Bool) (r : Run P), r.state 0 = initial P x ∧ Admissible P r ∧
      ∀ (v : Rate) t, margin e (partialAward (r.state t) e v (leastOverlap p)) =
        worstMargin e p v := by
  have fails := no_consensus P hn ha hv
  unfold Terminates at fails
  push Not at fails
  obtain ⟨x, r, init, fair, quiet⟩ := fails
  refine ⟨x, r, init, fair, fun v t => ?_⟩
  rw [margin_formula, ite_eq_left (escrow_bounds ..).2]
  have h : ¬ ∃ b, Decided (r.state t) b := fun ⟨b,h⟩ => quiet t b h
  simp [partialAward, vested, h, leastOverlap, worstMargin, overlapFloor]

/-- The division-free form covers zero guaranteed overlap and every real target. -/
theorem robust_escrow_margin_iff {n : ℕ} {S M : Type*} (P : Protocol n S M) (hn : 2 ≤ n)
    (ha : Agreement P) (hv : Validity P) (e : Environment) (p v : Rate) (m : ℝ) :
    RobustEscrow P e p v m ↔ m ≤ worstMargin e p v := by
  constructor
  · intro h
    obtain ⟨x,r,init,fair,heq⟩ := worst_escrow_run P hn ha hv e p
    obtain ⟨t,ht⟩ := h (leastOverlap p) x r init fair
    exact ((randomized_margin_iff ..).1 (ht t le_rfl)).trans_eq (heq v t)
  · intro h c _ r _ _
    refine ⟨0, fun t _ => (randomized_margin_iff ..).2 ?_⟩
    obtain ⟨lo,hi⟩ := escrow_bounds (r.state t) e v c
    rw [margin_formula, ite_eq_left hi]
    exact h.trans (sub_le_sub_right (mul_le_mul_of_nonneg_left lo (accuracy_pos e).le) _)

theorem zero_overlap_escrow_iff {n : ℕ} {S M : Type*} (P : Protocol n S M) (hn : 2 ≤ n)
    (ha : Agreement P) (hv : Validity P) (e : Environment) (p v : Rate)
    (hp : p.val ≤ 1/2) (m : ℝ) : RobustEscrow P e p v m ↔ m ≤ -e.R := by
  rw [robust_escrow_margin_iff P hn ha hv]
  have hz : overlapFloor p = 0 := max_eq_left (by linarith)
  simp [worstMargin, hz]

/-- Required fraction for a positive overlap floor. A value above one signals
an infeasible target. The maximum with zero permits already satisfied targets. -/
def vestingCutoff (e : Environment) (p : Rate) (m : ℝ) :=
  max 0 ((m+e.R) / (e.q * overlapFloor p * balancedAward e))

theorem partial_vesting_private_asynchronous_escrow_iff {n : ℕ} {S M : Type*}
    (P : Protocol n S M) (hn : 2 ≤ n) (ha : Agreement P) (hv : Validity P)
    (e : Environment) {s : ℝ} (hs : 1 ≤ s) (p v : Rate) (hfloor : 0 < overlapFloor p)
    (m : ℝ) :
    ((meritsAudit e).PureDP s ∧ RobustEscrow P e p v m) ↔
      e.q ≤ s/(1+s) ∧ vestingCutoff e p m ≤ v.val := by
  rw [merits_private_iff e hs, robust_escrow_margin_iff P hn ha hv, vestingCutoff,
    max_le_iff, and_iff_right v.2.1, div_le_iff₀
      (mul_pos (mul_pos (accuracy_pos e) hfloor) (balancedAward_pos e))]
  unfold worstMargin
  constructor <;> rintro ⟨hq,h⟩ <;> exact ⟨hq, by linarith only [h]⟩

theorem below_cutoff_counterexample {n : ℕ} {S M : Type*} (P : Protocol n S M) (hn : 2 ≤ n)
    (ha : Agreement P) (hv : Validity P) (e : Environment) (p v : Rate)
    (hl : 0 < overlapFloor p) (m : ℝ) (h : v.val < vestingCutoff e p m) :
    ∃ (x : Fin n → Bool) (r : Run P), r.state 0 = initial P x ∧ Admissible P r ∧
      ∀ t, margin e (partialAward (r.state t) e v (leastOverlap p)) < m := by
  obtain ⟨x,r,init,fair,heq⟩ := worst_escrow_run P hn ha hv e p
  refine ⟨x,r,init,fair,fun t => ?_⟩
  rw [heq]
  have hdiv := (lt_max_iff.mp h).resolve_left v.2.1.not_gt
  have k := (lt_div_iff₀ (mul_pos (mul_pos (accuracy_pos e) hl) (balancedAward_pos e))).1 hdiv
  unfold worstMargin
  linarith only [k]

end Escrow

section OptimalMerits

open DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility
open DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing

/-- Keep retaliation and fines fixed and spend the full symmetric privacy budget. -/
def bestMerits (e : Environment) (s : ℝ) (hs : 1 < s) : Environment where
  q := s/(1+s)
  R := e.R
  F := e.F
  informative := (lt_div_iff₀ (by linarith)).2 (by linarith)
  atMostOne := (div_le_iff₀ (by linarith)).2 (by linarith)
  retaliation_pos := e.retaliation_pos
  penalty_pos := e.penalty_pos

/-- Optimize also over the merits verifier. The balanced nominal collateral
is set using the chosen accuracy. Saturated randomized response is constructive. -/
theorem optimal_private_vesting_iff {n : ℕ} {S M : Type*} (P : Protocol n S M) (hn : 2 ≤ n)
    (ha : Agreement P) (hv : Validity P) (e : Environment) {s : ℝ} (hs : 1 < s)
    (p v : Rate) (hl : 0 < overlapFloor p) (m : ℝ) :
    (∃ f : Environment, f.R = e.R ∧ f.F = e.F ∧ (meritsAudit f).PureDP s ∧
      RobustEscrow P f p v m) ↔ vestingCutoff (bestMerits e s hs) p m ≤ v.val := by
  let b := bestMerits e s hs
  have sharp := partial_vesting_private_asynchronous_escrow_iff P hn ha hv b hs.le p v hl m
  have sat : b.q = s/(1+s) := rfl
  constructor
  · rintro ⟨f,hR,hF,hp,hr⟩
    have hq : f.q ≤ b.q := (merits_private_iff f hs.le).1 hp
    have award : balancedAward f ≤ balancedAward b := by
      unfold balancedAward
      change f.R + f.q*f.F ≤ e.R+b.q*e.F
      rw [hR, hF]
      exact add_le_add_right (mul_le_mul_of_nonneg_right hq e.penalty_pos.le) _
    have nonneg := mul_nonneg v.2.1 hl.le
    have hscaled := mul_le_mul_of_nonneg_left award nonneg
    have monotone := mul_le_mul hq hscaled (mul_nonneg nonneg (balancedAward_pos f).le)
      (accuracy_pos b).le
    have target := (robust_escrow_margin_iff P hn ha hv f p v m).1 hr
    apply (sharp.1 ⟨(merits_private_iff b hs.le).2 sat.le,
      (robust_escrow_margin_iff P hn ha hv b p v m).2 ?_⟩).2
    unfold worstMargin at target ⊢
    change _ ≤ _ - e.R
    rw [hR] at target
    linarith only [target, monotone]
  · intro h
    obtain ⟨hp,hr⟩ := sharp.2 ⟨sat.le,h⟩
    exact ⟨b,rfl,rfl,hp,hr⟩

theorem cutoff_attains {n : ℕ} {S M : Type*} (P : Protocol n S M) (hn : 2 ≤ n)
    (ha : Agreement P) (hv : Validity P) (e : Environment) {s : ℝ} (hs : 1 ≤ s)
    (hq : e.q ≤ s/(1+s)) (p : Rate) (hl : 0 < overlapFloor p) (m : ℝ)
    (feasible : vestingCutoff e p m ≤ 1) :
    let v : Rate := ⟨vestingCutoff e p m, le_max_left .., feasible⟩
    (meritsAudit e).PureDP s ∧ RobustEscrow P e p v m :=
  (partial_vesting_private_asynchronous_escrow_iff P hn ha hv e hs p _ hl m).2 ⟨hq,le_rfl⟩

end OptimalMerits

section Examples

def witnessGame : TrustGame :=
  ⟨3, 1, by norm_num, 0, by norm_num, ⟨1/2, by norm_num, by norm_num⟩⟩

/-- Randomly thin positive bits by one half. The resulting one-eighth false
alarm rate still attains the exact frontier at that cap. -/
theorem thinned_signal_witness :
    ∃ (K : SignalKernel Bool 3) (π : Bool → Rate), (π true).val = 1/2 ∧
      alarmRate K.coop π = 1/8 ∧ alarmRate K.defect π = 3/8 ∧
      (inducedAudit K π).capacity witnessGame = 4/17 ∧
      (cappedResponse 3 (by norm_num) ⟨1/8, by constructor <;> norm_num⟩).capacity witnessGame =
        4/17 := by
  let A : BinaryAudit := ⟨⟨1/4, by constructor <;> norm_num⟩, ⟨3/4, by constructor <;> norm_num⟩⟩
  have hp : A.PureDP 3 := (pureDP_iff A (by norm_num)).2 (by norm_num [A])
  refine ⟨binaryKernel (by norm_num) A hp, (fun b => if b then ⟨1/2, by constructor <;> norm_num⟩
    else 0), ?_⟩
  norm_num [inducedAudit, alarmRate, binaryKernel, A, BinaryAudit.capacity, witnessGame,
    cappedResponse, optimalAlarm, min_def]

/-- The crossing audit has rates one fifth and four fifths. With no
multiplicative privacy loss the optimal audit instead spends only additive slack. -/
theorem two_round_witness :
    (∀ g : ℝ, (∃ A : BinaryAudit, ApproxPrivate 3 (1/5) A ∧ A.α.val ≤ 1/2 ∧
      RepairEquilibrium witnessGame 2 A g) ↔ g ≤ 18/23) ∧
    (∀ g : ℝ, (∃ A : BinaryAudit, ApproxPrivate 1 (1/5) A ∧ A.α.val ≤ 1/2 ∧
      RepairEquilibrium witnessGame 2 A g) ↔ g ≤ 3/10) := by
  have h (s : ℝ) (hs : 1 ≤ s) (g : ℝ) := t_round_approx_dp_deterrence_frontier
    witnessGame (T := 2) (by decide) hs ⟨1/5, by constructor <;> norm_num⟩
    ⟨1/2, by constructor <;> norm_num⟩ g
  constructor <;> intro g
  · convert h 3 (by norm_num) g using 1; norm_num [frontier, capacity, crossing,
      weight, witnessGame, min_def, max_def]
  · convert h 1 le_rfl g using 1; norm_num [frontier, capacity, crossing,
      weight, witnessGame, min_def, max_def]

open DDF.FrontierDiscovery.DistributedConsensusFLPImpossibility
open DDF.FrontierDiscovery.OptimalMechanismDesignForTruthfulWhistleblowing

def exampleMerits : Environment := ⟨3/4, 1, 4, by norm_num, by norm_num, by norm_num, by norm_num⟩
def threeQuarters : Rate := ⟨3/4, by constructor <;> norm_num⟩

/-- Node zero can issue its initial bit. A crash of that node can withhold the verdict. -/
def leader : Protocol 2 Bool Unit where
  start _ b := b
  act p b _ := ⟨b, if p = 0 then some b else none, []⟩

private theorem leader_invariant {x : Fin 2 → Bool} {C : Config 2 Bool Unit}
    (h : Reach leader (initial leader x) C) :
    ∀ i, (C i).state = x i ∧ ∀ b, (C i).vote = some b → b = x 0 := by
  let inv (D : Config 2 Bool Unit) := ∀ i, (D i).state = x i ∧
    ∀ b, (D i).vote = some b → b = x 0
  have keep {D F : Config 2 Bool Unit} {l} (ex : Exec leader D l F) : inv D → inv F := by
    induction ex with
    | nil => exact id
    | @cons D F ev l _ _ ih =>
      intro good
      apply ih
      intro i
      by_cases same : i = ev.1
      · subst i
        simp only [step, Function.update_self, leader]
        refine ⟨(good ev.1).1, ?_⟩
        intro b hb
        cases he : (D ev.1).vote with
        | some c =>
          simp [he] at hb
          exact hb ▸ (good ev.1).2 c he
        | none =>
          by_cases hl : ev.1 = 0
          · rw [he] at hb
            simpa [hl, (good 0).1, eq_comm] using hb
          · simp [he, hl] at hb
      · simpa only [step, Function.update_of_ne same] using good i
  obtain ⟨_,ex⟩ := h
  exact keep ex (fun i => ⟨rfl, by simp [initial]⟩)

theorem leader_safe : Agreement leader ∧ Validity leader := by
  constructor
  · rintro C ⟨x,h⟩ b v ⟨i,hi⟩ ⟨j,hj⟩
    exact ((leader_invariant h i).2 b hi).trans ((leader_invariant h j).2 v hj).symm
  · rintro b C h v ⟨i,hi⟩
    exact (leader_invariant h i).2 v hi

theorem partial_vesting_witness :
    vestingCutoff exampleMerits threeQuarters (1/5) = 4/5 ∧
    ∀ v : Rate, ((meritsAudit exampleMerits).PureDP 3 ∧
      RobustEscrow leader exampleMerits threeQuarters v (1/5)) ↔ 4/5 ≤ v.val := by
  have h : vestingCutoff exampleMerits threeQuarters (1/5) = 4/5 := by
    norm_num [vestingCutoff, exampleMerits, threeQuarters, balancedAward, overlapFloor, max_def]
  refine ⟨h, fun v => ?_⟩
  rw [partial_vesting_private_asynchronous_escrow_iff leader (by decide) leader_safe.1
    leader_safe.2 exampleMerits (by norm_num : (1:ℝ) ≤ 3) threeQuarters v
    (by norm_num [overlapFloor, threeQuarters, max_def]), h]
  norm_num [exampleMerits]

end Examples

universe v

/-- Sharpness at fixed size, the two incentive frontiers, composition, and the
private escrow implementation with its persistent failure witness. -/
theorem general_dp_deterrence_and_partial_vesting_master :
    (type_of% @fixed_size_edge) ∧
    (type_of% @binary_alarm_optimal_among_finite_dp_signals.{u}) ∧
    (type_of% @finite_signal_gain_interval) ∧ (type_of% @t_round_approx_dp_deterrence_frontier) ∧
    (type_of% @prescribed_receipts) ∧ (type_of% @one_round_pure_recovery) ∧
    (type_of% @composed_audit_deterrence_bound.{u}) ∧
    (type_of% @partial_vesting_private_asynchronous_escrow_iff.{u,v}) ∧
    (type_of% @optimal_private_vesting_iff.{u,v}) ∧
    (type_of% @cutoff_attains.{u,v}) ∧
    (type_of% @below_cutoff_counterexample.{u,v}) ∧
    (type_of% thinned_signal_witness) ∧ (type_of% two_round_witness) ∧
    (type_of% partial_vesting_witness) :=
  ⟨@fixed_size_edge, @binary_alarm_optimal_among_finite_dp_signals,
    @finite_signal_gain_interval, @t_round_approx_dp_deterrence_frontier, @prescribed_receipts, @one_round_pure_recovery,
    @composed_audit_deterrence_bound, @partial_vesting_private_asynchronous_escrow_iff,
    @optimal_private_vesting_iff, @cutoff_attains, @below_cutoff_counterexample,
    thinned_signal_witness, two_round_witness, partial_vesting_witness⟩

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} depends on {dep}"

end

end DDF.FrontierDiscovery.GeneralDPDeterrenceAndPartialVestingEscrow
