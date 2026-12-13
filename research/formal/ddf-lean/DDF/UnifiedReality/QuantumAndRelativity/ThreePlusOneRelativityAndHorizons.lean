import DDF.Physics.SpacetimeCausalityAndRelativity
import DDF.Reality.TypedBridgeConstitution
import Lean.Util.CollectAxioms

/-!
# Observer clocks, causal dependence and two event horizons

Units give light speed one. Petition histories are sets of physical events.
A rule's dependence compares answers on two histories at the same reply event.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons

open DDF.Physics.SpacetimeCausalityAndRelativity
open DDF.Reality.TypedBridgeConstitution
open scoped InnerProductSpace

noncomputable section

abbrev Event31 := Minkowski13
abbrev Frame31 := {nv : Space3 × ℝ // ‖nv.1‖ = 1 ∧ |nv.2| < 1}
abbrev CausalFuture31 (p e : Event31) := CausalFuture p e
abbrev CausalLE31 (p e : Event31) := CausalLE p e

theorem causalFuture31_iff (p e : Event31) :
    CausalFuture31 p e ↔ p.1 < e.1 ∧ ‖e.2 - p.2‖ ≤ e.1 - p.1 := by
  rw [CausalFuture31, causalFuture_iff_time_and_le, CausalLE, dist_comm, dist_eq_norm_sub]

def coordinates31 (f : Frame31) := boost f.val.1 f.val.2
def Earlier31 (f : Frame31) (p e : Event31) := (coordinates31 f p).1 < (coordinates31 f e).1

private theorem clock_lt (f : Frame31) (p e : Event31) :
    Earlier31 f p e ↔ f.val.2 * ⟪f.val.1, e.2 - p.2⟫_ℝ < e.1 - p.1 := by
  change gamma _ * (p.1 - f.val.2 * ⟪f.val.1, p.2⟫_ℝ) <
    gamma _ * (e.1 - f.val.2 * ⟪f.val.1, e.2⟫_ℝ) ↔ _
  rw [mul_lt_mul_iff_right₀ (gamma_pos f.property.2), inner_sub_right, mul_sub]
  constructor <;> intro h <;> linarith only [h]

def axisFrame (i : Fin 3) (v : ℝ) (hv : |v| < 1) : Frame31 :=
  ⟨(EuclideanSpace.single i 1, v), by simp [EuclideanSpace.single], hv⟩

def rest31 := axisFrame 0 0 (by norm_num)

private theorem rest_clock (p e : Event31) : Earlier31 rest31 p e ↔ p.1 < e.1 := by
  simp [clock_lt, rest31, axisFrame]

private theorem radial_axis (x : Space3) :
    ∃ n : Space3, ‖n‖ = 1 ∧ ‖x‖ • n = x := by
  by_cases hx : x = 0
  · exact ⟨rest31.val.1, rest31.property.1, by simp [hx]⟩
  · exact ⟨‖x‖⁻¹ • x, norm_smul_inv_norm hx, by simp [smul_smul, hx]⟩

/-- A boost along the separation makes an exterior event simultaneous with the tip. -/
theorem earlier_in_every_3d_frame_iff_causal (p e : Event31) :
    (∀ f, Earlier31 f p e) ↔ CausalFuture31 p e := by
  refine ⟨fun allFrames => ?_, fun edge f => (boost_preserves_future f.property.1 f.property.2 edge).1⟩
  have ht := (rest_clock p e).mp (allFrames rest31)
  apply (causalFuture31_iff p e).mpr
  refine ⟨ht, ?_⟩
  by_contra! outside
  let x := e.2 - p.2
  have hx : 0 < ‖x‖ := (sub_pos.mpr ht).trans outside
  obtain ⟨n, hn, radial⟩ := radial_axis x
  have proj : ⟪n, x⟫_ℝ = ‖x‖ := by
    calc
      _ = ⟪n, ‖x‖ • n⟫_ℝ := congrArg (fun y => ⟪n, y⟫_ℝ) radial.symm
      _ = _ := by simp [real_inner_smul_right, hn]
  let f : Frame31 := ⟨(n, (e.1 - p.1) / ‖x‖), hn, by
    rw [abs_of_pos (div_pos (sub_pos.mpr ht) hx), div_lt_one hx]
    exact outside⟩
  have strict := (clock_lt f p e).mp (allFrames f)
  change (e.1 - p.1) / ‖x‖ * ⟪n, x⟫_ℝ < e.1 - p.1 at strict
  rw [proj, div_mul_cancel₀ _ hx.ne'] at strict
  exact lt_irrefl _ strict

abbrev Plan31 := Set Event31 → Event31 → Prop

def DependsOn31 (rel : Event31 → Event31 → Prop) (P : Plan31) : Prop :=
  ∀ H K e, (∀ p, rel p e → (p ∈ H ↔ p ∈ K)) → (P H e ↔ P K e)

abbrev SequentialIn31 (f : Frame31) := DependsOn31 (Earlier31 f)

def FinitelyObserved31 (P : Plan31) : Prop :=
  ∀ H e, ∃ s : Finset Event31, ∀ K, (∀ p ∈ s, p ∈ H ↔ p ∈ K) → (P H e ↔ P K e)

def Influences31 (P : Plan31) (p e : Event31) : Prop :=
  ∃ H K, (∀ q, q ≠ p → (q ∈ H ↔ q ∈ K)) ∧ P H e ∧ ¬ P K e

def petitionPlan31 (rel : Event31 → Event31 → Prop) : Plan31 :=
  fun H e => ∃ p ∈ H, rel p e

def Covariant31 (P : Plan31) : Prop :=
  ∀ f H e, P (coordinates31 f '' H) (coordinates31 f e) ↔ P H e

private theorem petition_covariant {rel : Event31 → Event31 → Prop}
    (law : ∀ f p e, rel (coordinates31 f p) (coordinates31 f e) ↔ rel p e) :
    Covariant31 (petitionPlan31 rel) := by
  intro f H e
  constructor
  · rintro ⟨_, ⟨p, hp, rfl⟩, edge⟩
    exact ⟨p, hp, (law f p e).mp edge⟩
  · rintro ⟨p, hp, edge⟩
    exact ⟨_, ⟨p, hp, rfl⟩, (law f p e).mpr edge⟩

private theorem petition_depends (rel : Event31 → Event31 → Prop) :
    DependsOn31 rel (petitionPlan31 rel) := by
  intro H K e h
  constructor <;> rintro ⟨p, hp, edge⟩
  · exact ⟨p, (h p edge).mp hp, edge⟩
  · exact ⟨p, (h p edge).mpr hp, edge⟩

private theorem petition_influence (rel : Event31 → Event31 → Prop) (p e : Event31) :
    Influences31 (petitionPlan31 rel) p e ↔ rel p e := by
  constructor
  · rintro ⟨H, K, agree, ⟨q, hq, edge⟩, no⟩
    by_cases eq : q = p
    · exact eq ▸ edge
    · exact (no ⟨q, (agree q eq).mp hq, edge⟩).elim
  · intro edge
    exact ⟨{p}, ∅, fun q h => by simp [h], ⟨p, rfl, edge⟩, fun ⟨_, h, _⟩ => h⟩

private theorem cone_sequential {P : Plan31} (h : DependsOn31 CausalFuture31 P) (f : Frame31) :
    SequentialIn31 f P := fun H K e agree => h H K e fun p edge =>
  agree p ((earlier_in_every_3d_frame_iff_causal p e).mpr edge f)

theorem light_cone_3d_exact :
    Covariant31 (petitionPlan31 CausalFuture31) ∧
    (∀ f, SequentialIn31 f (petitionPlan31 CausalFuture31)) ∧
    ∀ p e, Influences31 (petitionPlan31 CausalFuture31) p e ↔ CausalFuture31 p e :=
  ⟨petition_covariant fun f => causalFuture_boost_iff f.property.1 f.property.2,
    fun f H K e agree => petition_depends CausalFuture31 H K e fun p edge =>
      agree p ((earlier_in_every_3d_frame_iff_causal p e).mpr edge f),
    petition_influence _⟩

theorem finite_observation_3d_causal_locality (P : Plan31) (finite : FinitelyObserved31 P) :
    (∀ f, SequentialIn31 f P) ↔ DependsOn31 CausalFuture31 P := by
  classical
  refine ⟨?_, cone_sequential⟩
  intro seq H K e agree
  let mix (s : Finset Event31) : Set Event31 := {p | if p ∈ s then p ∈ K else p ∈ H}
  have stable (s : Finset Event31) : P H e ↔ P (mix s) e := by
    induction s using Finset.induction_on with
    | empty => simp [mix]
    | @insert p s _ ih =>
      apply ih.trans
      by_cases edge : CausalFuture31 p e
      · apply seq rest31
        intro q _
        by_cases eq : q = p
        · subst q
          simp [mix, agree p edge]
        · simp [mix, eq]
      · obtain ⟨f, unseen⟩ := not_forall.mp (mt (earlier_in_every_3d_frame_iff_causal p e).mp edge)
        apply seq f
        intro q hq
        have ne : q ≠ p := fun eq => unseen (eq ▸ hq)
        simp [mix, ne]
  obtain ⟨s, settles⟩ := finite K e
  exact (stable s).trans ((settles (mix s) (fun p hp => by simp [mix, hp])).symm)

def toward31 := axisFrame 0 (1/10) (by norm_num)
def away31 := axisFrame 0 (-(1/10)) (by norm_num)
def transverse31 := axisFrame 1 (1/10) (by norm_num)
def andromeda31 : Event31 := (1, EuclideanSpace.single 0 100)

theorem andromeda_paradox_three_observer_split :
    (∀ f, coordinates31 f 0 = 0) ∧ Spacelike andromeda31 ∧
    Earlier31 toward31 andromeda31 0 ∧ Earlier31 away31 0 andromeda31 ∧
    Earlier31 rest31 0 andromeda31 ∧ Earlier31 transverse31 0 andromeda31 ∧
    ¬ ∃ settled : Prop, ∀ f, settled ↔ Earlier31 f andromeda31 0 := by
  have toward : Earlier31 toward31 andromeda31 0 := by
    norm_num [clock_lt, toward31, axisFrame, andromeda31, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
  have away : Earlier31 away31 0 andromeda31 := by
    norm_num [clock_lt, away31, axisFrame, andromeda31, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
  refine ⟨fun f => map_zero _, ?_, toward, away, (rest_clock ..).mpr (by norm_num [andromeda31]), ?_, ?_⟩
  · norm_num [Spacelike, eta_self, andromeda31, EuclideanSpace.single]
  · norm_num [clock_lt, transverse31, axisFrame, andromeda31, EuclideanSpace.inner_single_left,
      PiLp.single_apply]
  · rintro ⟨_, h⟩
    have all : ∀ f, Earlier31 f andromeda31 0 := fun f => (h f).mp ((h toward31).mpr toward)
    have hcf : CausalFuture31 andromeda31 0 :=
      (earlier_in_every_3d_frame_iff_causal andromeda31 0).mp all
    have hlt : andromeda31.1 < (0 : Event31).1 := ((causalFuture31_iff andromeda31 0).mp hcf).1
    norm_num [andromeda31] at hlt

/-- An open ball on the slice lies strictly inside one spatial section of the cone
and strictly outside the other. The displacement extends the line of centers. -/
theorem separating_slice_ball (p e : Event31) (outside : ¬ CausalLE31 e p)
    (T : ℝ) (he : T < e.1) :
    ∃ c : Space3, ∃ ε > 0, ∀ x ∈ Metric.ball c ε,
      dist x e.2 < e.1 - T ∧ p.1 - T < dist x p.2 := by
  let d := ‖e.2 - p.2‖
  have gap : p.1 - e.1 < d := by simpa [CausalLE31, CausalLE, dist_eq_norm_sub, d] using outside
  obtain ⟨n, hn, radial⟩ := radial_axis (e.2 - p.2)
  obtain ⟨r, lo, hi⟩ := exists_between (show max 0 (p.1 - T - d) < e.1 - T from
    max_lt (sub_pos.mpr he) (by linarith only [gap]))
  have hr := (le_max_left _ _).trans_lt lo
  have far := (le_max_right _ _).trans_lt lo
  let c := e.2 + r • n
  have nearDist : dist c e.2 = r := by simp [c, dist_eq_norm_sub, norm_smul, hn, abs_of_pos hr]
  have farDist : dist c p.2 = d + r := by
    have disp : c - p.2 = (d + r) • n := by
      rw [add_smul, show d • n = e.2 - p.2 from radial]
      dsimp [c]
      abel
    rw [dist_eq_norm_sub, disp, norm_smul, hn, Real.norm_eq_abs, mul_one,
      abs_of_nonneg (add_nonneg (norm_nonneg _) hr.le)]
  let U : Set Space3 := {x | dist x e.2 < e.1 - T} ∩ {x | p.1 - T < dist x p.2}
  have op : IsOpen U := (isOpen_lt (continuous_id.dist continuous_const) continuous_const).inter
    (isOpen_lt continuous_const (continuous_id.dist continuous_const))
  have hc : c ∈ U := by
    change dist c e.2 < e.1 - T ∧ p.1 - T < dist c p.2
    rw [nearDist, farDist]
    exact ⟨hi, by linarith only [far]⟩
  obtain ⟨ε, pos, sub⟩ := Metric.isOpen_iff.mp op c hc
  exact ⟨c, ε, pos, sub⟩

theorem reply_datum_3d_outside_petitioner_past (p e : Event31) (outside : ¬ CausalLE31 e p)
    (T : ℝ) (he : T < e.1) :
    ∃ x : Space3, CausalFuture31 (T, x) e ∧ ¬ CausalFuture31 (T, x) p := by
  obtain ⟨c, ε, pos, sub⟩ := separating_slice_ball p e outside T he
  obtain ⟨inside, beyond⟩ := sub c (Metric.mem_ball_self pos)
  exact ⟨c, (causalFuture_iff_time_and_le ..).mpr ⟨he, inside.le⟩,
    fun h => beyond.not_ge ((causalFuture_iff_time_and_le ..).mp h).2⟩

theorem equal_time_transverse_slice_ball (p e : Event31) (ne : e ≠ p) (same : e.1 = p.1)
    (T : ℝ) (he : T < e.1) :
    ∃ c : Space3, ∃ ε > 0, ∀ x ∈ Metric.ball c ε,
      CausalFuture31 (T, x) e ∧ ¬ CausalFuture31 (T, x) p := by
  have outside : ¬ CausalLE31 e p := by
    intro h
    exact ne (Prod.ext same (dist_le_zero.mp (by simpa [CausalLE31, CausalLE, same] using h)))
  obtain ⟨c, ε, pos, sub⟩ := separating_slice_ball p e outside T he
  refine ⟨c, ε, pos, fun x hx => ?_⟩
  obtain ⟨inside, beyond⟩ := sub x hx
  exact ⟨(causalFuture_iff_time_and_le ..).mpr ⟨he, inside.le⟩,
    fun h => beyond.not_ge ((causalFuture_iff_time_and_le ..).mp h).2⟩

def rindlerWorldline (a τ : ℝ) : Event31 :=
  (Real.sinh (a * τ) / a, EuclideanSpace.single 0 (Real.cosh (a * τ) / a))

/-- The null coordinate x minus t is positive on the entire accelerated worldline. -/
theorem rindler_wedge_silence {a : ℝ} (ha : 0 < a) (p : Event31) (hp : p.2 0 ≤ p.1)
    (τ : ℝ) : ¬ CausalFuture31 p (rindlerWorldline a τ) := by
  intro edge
  let q := rindlerWorldline a τ
  have cone : ‖q.2 - p.2‖ ≤ q.1 - p.1 := ((causalFuture31_iff ..).mp edge).2
  have coord : q.2 0 - p.2 0 ≤ ‖q.2 - p.2‖ :=
    (le_abs_self _).trans (PiLp.norm_apply_le (q.2 - p.2) 0)
  have gap : q.1 < q.2 0 := by
    simpa [q, rindlerWorldline, PiLp.single_apply] using
      (div_lt_div_of_pos_right (Real.sinh_lt_cosh (a * τ)) ha)
  linarith only [cone, coord, gap, hp]

def horizonRadius (H t₀ : ℝ) := Real.exp (-H * t₀) / H

def comovingLightDistance (H t₀ T : ℝ) := ∫ s in t₀..T, Real.exp (-H * s)

theorem desitter_conformal_distance {H : ℝ} (hH : 0 < H) (t₀ T : ℝ) :
    comovingLightDistance H t₀ T = (Real.exp (-H * t₀) - Real.exp (-H * T)) / H ∧
    comovingLightDistance H t₀ T < horizonRadius H t₀ := by
  have scale := intervalIntegral.mul_integral_comp_mul_left
    (a := t₀) (b := T) (f := Real.exp) (-H)
  rw [integral_exp] at scale
  have exactDist : comovingLightDistance H t₀ T =
      (Real.exp (-H * t₀) - Real.exp (-H * T)) / H := by
    apply (eq_div_iff hH.ne').mpr
    change (∫ s in t₀..T, Real.exp (-H * s)) * H = _
    linarith only [scale]
  refine ⟨exactDist, ?_⟩
  rw [exactDist, horizonRadius]
  exact div_lt_div_of_pos_right (sub_lt_self _ (Real.exp_pos _)) hH

/-- Comoving coordinates in the flat slicing with scale factor exp(Ht). -/
def DesitterFuture (H : ℝ) (p e : Event31) : Prop :=
  p.1 < e.1 ∧ dist p.2 e.2 ≤ comovingLightDistance H p.1 e.1

theorem rindler_and_desitter_horizon_permanent_silence :
    (∀ a > 0, ∀ p : Event31, p.2 0 ≤ p.1 → ∀ τ, ¬ CausalFuture31 p (rindlerWorldline a τ)) ∧
    (∀ H > 0, ∀ t₀ T : ℝ, t₀ ≤ T →
      comovingLightDistance H t₀ T = (Real.exp (-H * t₀) - Real.exp (-H * T)) / H ∧
      comovingLightDistance H t₀ T < horizonRadius H t₀ ∧
      ∀ d ≥ horizonRadius H t₀, ¬ d ≤ comovingLightDistance H t₀ T) := by
  refine ⟨fun _ => rindler_wedge_silence, fun _ hH t₀ T _ => ?_⟩
  obtain ⟨value, strict⟩ := desitter_conformal_distance hH t₀ T
  exact ⟨value, strict, fun _ hd => (strict.trans_le hd).not_ge⟩

private theorem influence_requires_edge {P : Plan31} {rel : Event31 → Event31 → Prop}
    (depends : DependsOn31 rel P) {p e : Event31} (hit : Influences31 P p e) : rel p e := by
  obtain ⟨H, K, agree, yes, no⟩ := hit
  by_contra absent
  exact no ((depends H K e (fun q hq => agree q (fun eq => absent (eq ▸ hq)))).mp yes)

/-- Even without finite observation, a single changed petition behind either horizon
cannot change the answer of a rule with the specified causal dependence. -/
theorem horizon_excludes_individual_response (P : Plan31) :
    ((∀ f, SequentialIn31 f P) → ∀ a > 0, ∀ p : Event31, p.2 0 ≤ p.1 →
      ∀ τ, ¬ Influences31 P p (rindlerWorldline a τ)) ∧
    (∀ H > 0, DependsOn31 (DesitterFuture H) P → ∀ p e,
      horizonRadius H p.1 ≤ dist p.2 e.2 → ¬ Influences31 P p e) := by
  constructor
  · intro seq a ha p hp τ hit
    exact rindler_and_desitter_horizon_permanent_silence.1 a ha p hp τ
      ((earlier_in_every_3d_frame_iff_causal ..).mp fun f => influence_requires_edge (seq f) hit)
  · intro H hH localRule p e hd hit
    have edge := influence_requires_edge localRule hit
    exact (rindler_and_desitter_horizon_permanent_silence.2 H hH p.1 e.1 edge.1.le).2.2
      (dist p.2 e.2) hd edge.2

def preferredPlan31 := petitionPlan31 (Earlier31 rest31)

/-- The chosen cosmic clock reads every strictly earlier site. This is a rule on
histories. Its extra dependencies do not describe light propagation. -/
theorem preferred_cmb_foliation_3d_witness :
    SequentialIn31 rest31 preferredPlan31 ∧
    (∀ p e, Influences31 preferredPlan31 p e ↔ p.1 < e.1) ∧
    Influences31 preferredPlan31 0 andromeda31 ∧ ¬ SequentialIn31 toward31 preferredPlan31 ∧
    (∃ p a τ, 0 < a ∧ ¬ CausalFuture31 p (rindlerWorldline a τ) ∧
      Influences31 preferredPlan31 p (rindlerWorldline a τ)) ∧
    (∀ H > 0, ∀ t₀ T : ℝ, t₀ < T → ∃ x : Space3,
      ¬ DesitterFuture H (t₀, x) (T, 0) ∧ Influences31 preferredPlan31 (t₀, x) (T, 0)) := by
  have reads (p e : Event31) : Influences31 preferredPlan31 p e ↔ p.1 < e.1 :=
    (petition_influence _ p e).trans (rest_clock p e)
  have hit := (reads 0 andromeda31).mpr (by norm_num [andromeda31])
  refine ⟨petition_depends _, reads, hit, fun seq =>
    lt_asymm andromeda_paradox_three_observer_split.2.2.1 (influence_requires_edge seq hit), ?_, ?_⟩
  · let p : Event31 := (-1, EuclideanSpace.single 0 (-2))
    exact ⟨p, 1, 0, zero_lt_one,
      rindler_wedge_silence zero_lt_one p (by norm_num [p, PiLp.single_apply]) 0,
      (reads ..).mpr (by norm_num [p, rindlerWorldline])⟩
  · intro H hH t₀ T hT
    let x : Space3 := EuclideanSpace.single 0 (horizonRadius H t₀)
    have hr : 0 < horizonRadius H t₀ := div_pos (Real.exp_pos _) hH
    have hd : dist x 0 = horizonRadius H t₀ := by
      simp [x, EuclideanSpace.single, Real.norm_eq_abs, abs_of_pos hr]
    exact ⟨x, fun edge => (desitter_conformal_distance hH t₀ T).2.not_ge (hd ▸ edge.2),
      (reads ..).mpr hT⟩

/-- A complete-course rule may read petition existence anywhere. Its covariance follows
from invariance of nonemptiness under the coordinate image. -/
theorem complete_course_global_witness :
    ∃ P : Plan31, Covariant31 P ∧ ∀ p e, Influences31 P p e :=
  ⟨petitionPlan31 (fun _ _ => True), petition_covariant (fun _ _ _ => Iff.rfl),
    fun p e => (petition_influence _ p e).mpr trivial⟩

/-- Covariant complete-course plans, cone-local plans, and preferred-cosmic-time plans
form three pairwise distinct response classes. -/
theorem three_plan_classes_pairwise_distinct :
    ∃ P_global : Plan31,
      let P_cone := petitionPlan31 CausalFuture31
      let P_cmb := preferredPlan31
      (Covariant31 P_global ∧ ∀ p e, Influences31 P_global p e) ∧
      (Covariant31 P_cone ∧ (∀ f, SequentialIn31 f P_cone) ∧
        ∀ p e, Influences31 P_cone p e ↔ CausalFuture31 p e) ∧
      (SequentialIn31 rest31 P_cmb ∧ ¬ SequentialIn31 toward31 P_cmb ∧
        (∀ p e, Influences31 P_cmb p e ↔ p.1 < e.1) ∧
        (∃ p a τ, 0 < a ∧ ¬ CausalFuture31 p (rindlerWorldline a τ) ∧
          Influences31 P_cmb p (rindlerWorldline a τ)) ∧
        (∀ H > 0, ∀ t₀ T : ℝ, t₀ < T → ∃ x : Space3,
          ¬ DesitterFuture H (t₀, x) (T, 0) ∧ Influences31 P_cmb (t₀, x) (T, 0))) ∧
      P_global ≠ P_cone ∧ P_global ≠ P_cmb ∧ P_cone ≠ P_cmb := by
  obtain ⟨P_global, hCovG, hInfG⟩ := complete_course_global_witness
  obtain ⟨hCovC, hSeqC, hInfC⟩ := light_cone_3d_exact
  obtain ⟨hSeqRest, hInfCMB, _, hNotSeqToward, hRindCMB, hDesCMB⟩ :=
    preferred_cmb_foliation_3d_witness
  refine ⟨P_global, ⟨hCovG, hInfG⟩, ⟨hCovC, hSeqC, hInfC⟩,
    ⟨hSeqRest, hNotSeqToward, hInfCMB, hRindCMB, hDesCMB⟩, ?_, ?_, ?_⟩
  · intro hEq
    have hCf : CausalFuture31 andromeda31 0 :=
      (hInfC andromeda31 0).mp (hEq ▸ hInfG andromeda31 0)
    have hlt : andromeda31.1 < (0 : Event31).1 := ((causalFuture31_iff andromeda31 0).mp hCf).1
    norm_num [andromeda31] at hlt
  · intro hEq
    have hlt : andromeda31.1 < (0 : Event31).1 :=
      (hInfCMB andromeda31 0).mp (hEq ▸ hInfG andromeda31 0)
    norm_num [andromeda31] at hlt
  · intro hEq
    exact hNotSeqToward (hEq ▸ hSeqC toward31)

def wave6RelativityHorizonsTransfers : List ConstraintTransfer :=
  [ { bridgeId := "XFER.W6REL.CONE"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``earlier_in_every_3d_frame_iff_causal).toString
      targetConsequenceName := (``light_cone_3d_exact).toString
      kind := .shapes
      eliminates := ["An exterior site strictly earlier in every boosted frame"]
      pricesOrShapes := "Null signals survive the intersection of all strict clock pasts."
      leavesOpen := "A petition rule can realize every causal edge."
      regime := "All subluminal boosts of Minkowski three-space and time." }
  , { bridgeId := "XFER.W6REL.FINITE"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``earlier_in_every_3d_frame_iff_causal).toString
      targetConsequenceName := (``finite_observation_3d_causal_locality).toString
      kind := .prices
      eliminates := ["A finitely observed all-frame sequential reply that distinguishes cone-identical histories"]
      pricesOrShapes := "A finite observation at each input permits replacement of one observed site at a time."
      leavesOpen := "The deciding finite set may depend on the history and reply site."
      regime := "Arbitrary petition histories with locally finite observations." }
  , { bridgeId := "XFER.W6REL.ANDROMEDA"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``earlier_in_every_3d_frame_iff_causal).toString
      targetConsequenceName := (``andromeda_paradox_three_observer_split).toString
      kind := .forbids
      eliminates := ["A single settled-past bit matching every observer for the distant event"]
      pricesOrShapes := "Opposite axial boosts disagree at the same origin while a transverse boost preserves rest order."
      leavesOpen := "A chosen clock can supply its own settled-past bit."
      regime := "Three inertial observers and a spacelike event at rest coordinates (1,100,0,0)." }
  , { bridgeId := "XFER.W6REL.SLICE"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``separating_slice_ball).toString
      targetConsequenceName := (``reply_datum_3d_outside_petitioner_past).toString
      kind := .shapes
      eliminates := ["Containment of the reply's entire past slice inside the petitioner's past when the reply cannot reach the petitioner"]
      pricesOrShapes := "A positive-radius ball of slice data can reach the reply while missing the petitioner."
      leavesOpen := "Which data a response actually reads remains a property of the plan."
      regime := "Spatially unrestricted flat Cauchy slices before the reply event." }
  , { bridgeId := "XFER.W6REL.HORIZONS"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``rindler_and_desitter_horizon_permanent_silence).toString
      targetConsequenceName := (``horizon_excludes_individual_response).toString
      kind := .forbids
      eliminates := ["A single horizon-excluded petition changing a causally restricted reply"]
      pricesOrShapes := "Uniform acceleration and exponential expansion give permanent silence through different geometric bounds."
      leavesOpen := "A complete-course rule can depend on data across a signal horizon."
      regime := "Positive proper acceleration in flat spacetime or positive constant Hubble expansion." }
  , { bridgeId := "XFER.W6REL.FOLIATION"
      sourceNode := .r2_causalRole
      targetNode := .r9_ultimateTelos
      sourceLawName := (``complete_course_global_witness).toString
      targetConsequenceName := (``three_plan_classes_pairwise_distinct).toString
      kind := .leavesOpen
      eliminates := ["Identifying all global, cone-local and preferred-time response rules"]
      pricesOrShapes := "Reading every earlier cosmic-time petition requires a choice of clock and permits horizon-crossing dependence."
      leavesOpen := "Covariant complete-course plans, cone-only histories and preferred-cosmic-time histories remain distinct options."
      regime := "Deterministic petition readouts with a stipulated cosmic rest foliation." } ]

theorem wave6RelativityHorizonsTransfers_verified :
    (wave6RelativityHorizonsTransfers.map ConstraintTransfer.bridgeId).Nodup ∧
    wave6RelativityHorizonsTransfers.length = 6 ∧
    wave6RelativityHorizonsTransfers.map ConstraintTransfer.bridgeId =
      ["CONE", "FINITE", "ANDROMEDA", "SLICE", "HORIZONS", "FOLIATION"].map ("XFER.W6REL." ++ ·) ∧
    ∀ k : TransferKind, (wave6RelativityHorizonsTransfers.map ConstraintTransfer.kind).contains k := by
  refine ⟨by decide, rfl, rfl, ?_⟩
  intro k
  cases k <;> decide

structure RelativityHorizonsResults : Prop where
  allFrameOrder : type_of% earlier_in_every_3d_frame_iff_causal
  coneRule : type_of% light_cone_3d_exact
  finiteReadout : type_of% finite_observation_3d_causal_locality
  observerSplit : type_of% andromeda_paradox_three_observer_split
  sliceDatum : type_of% reply_datum_3d_outside_petitioner_past
  transverseBall : type_of% equal_time_transverse_slice_ball
  permanentSilence : type_of% rindler_and_desitter_horizon_permanent_silence
  responseRestriction : type_of% horizon_excludes_individual_response
  preferredFoliation : type_of% preferred_cmb_foliation_3d_witness
  globalPlan : type_of% complete_course_global_witness
  transfers : type_of% wave6RelativityHorizonsTransfers_verified

theorem wave6_three_plus_one_relativity_and_horizons_master : RelativityHorizonsResults :=
  ⟨earlier_in_every_3d_frame_iff_causal, light_cone_3d_exact, finite_observation_3d_causal_locality,
    andromeda_paradox_three_observer_split, reply_datum_3d_outside_petitioner_past,
    equal_time_transverse_slice_ball, rindler_and_desitter_horizon_permanent_silence,
    horizon_excludes_individual_response, preferred_cmb_foliation_3d_witness,
    complete_course_global_witness, wave6RelativityHorizonsTransfers_verified⟩

end

end DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
