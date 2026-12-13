import DDF.Extensions.IntergenerationalObligationsAndEcology
import DDF.Foundations.DynamicalSystemsAndControl
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FinCases

/-!
# Planetary boundaries and intergenerational viability

A coordinate measures accumulated environmental pressure, for example the
depletion of a stock relative to its intact baseline. Higher values are worse.
During a generation, extraction adds pressure and the ecosystem has a renewal
capacity determined by its opening state. The next generation inherits the net
pressure, floored at zero. Thresholds are tested on these inherited states.

A safe ceiling and a higher tipping threshold serve different purposes. Beyond
the tipping threshold a coordinate loses its own renewal capacity regardless of
the other coordinates. Below it, renewal may depend on the entire system.
-/

namespace DDF.DeepReality.PlanetaryBoundariesAndSustainability

open scoped NNReal BigOperators

noncomputable section

/-- A pressure vector or extraction vector, expressed in boundary-specific units. -/
abbrev Profile (k : ℕ) := Fin k → ℝ≥0

/-- Controls may respond both to the generation and to its inherited pressures. -/
abbrev Policy (k : ℕ) := ℕ → Profile k → Profile k

structure BoundarySystem (k : ℕ) where
  ceiling : Profile k
  tip : Profile k
  ceiling_lt_tip : ∀ i, ceiling i < tip i
  regen : Profile k → Profile k
  collapse : ∀ x i, tip i < x i → regen x i = 0

namespace BoundarySystem

variable {k : ℕ} (M : BoundarySystem k)

/-- Every boundary must meet its own ceiling, including at generation zero. -/
def Safe (x : Profile k) : Prop := ∀ i, x i ≤ M.ceiling i

def Tipped (x : Profile k) (i : Fin k) : Prop := M.tip i < x i

/-- Unused renewal capacity cannot create negative pressure. -/
def step (x e : Profile k) : Profile k := fun i => x i + e i - M.regen x i

def run (p : Policy k) (initial : Profile k) : ℕ → Profile k
  | 0 => initial
  | n + 1 =>
    let x := run p initial n
    M.step x (p n x)

theorem safe_excludes_tipping {x : Profile k} (hx : M.Safe x) (i : Fin k) :
    ¬ M.Tipped x i := ((hx i).trans_lt (M.ceiling_lt_tip i)).not_gt

/-- The exact one-generation extraction budget includes any unused headroom. -/
theorem safe_step_iff (x e : Profile k) :
    M.Safe (M.step x e) ↔ ∀ i, x i + e i ≤ M.ceiling i + M.regen x i :=
  forall_congr' fun _ => tsub_le_iff_right

/-- Equality in the tipping budget lands at or below the threshold. -/
theorem tipped_step_iff (x e : Profile k) (i : Fin k) :
    M.Tipped (M.step x e) i ↔ M.tip i + M.regen x i < x i + e i :=
  lt_tsub_iff_right

section Irreversibility

/-- Once renewal has collapsed, every unit extracted adds one unit of pressure. -/
theorem step_of_tipped {x : Profile k} (e : Profile k) {i : Fin k} (h : M.Tipped x i) :
    M.step x e i = x i + e i := by
  simp [step, M.collapse x i h]

theorem tipped_next {x : Profile k} (e : Profile k) {i : Fin k} (h : M.Tipped x i) :
    M.Tipped (M.step x e) i := by
  change M.tip i < M.step x e i
  rw [M.step_of_tipped e h]
  exact lt_of_lt_of_le h (le_self_add ..)

variable {p : Policy k} {initial : Profile k} {m : ℕ} {i : Fin k}

/-- The same boundary stays tipped under every subsequent extraction policy. -/
theorem irreversible_tipping_trap (hit : M.Tipped (M.run p initial m) i) :
    ∀ t ≥ m, M.Tipped (M.run p initial t) i := by
  intro t ht
  induction t, ht using Nat.le_induction with
  | base => exact hit
  | succ t _ ih => exact M.tipped_next _ ih

/-- A generation that exceeds the tipping budget precludes a safe inheritance
at every later date, even when other coordinates remain below their ceilings. -/
theorem extraction_triggers_trap
    (overshoot : M.tip i + M.regen (M.run p initial m) i <
      M.run p initial m i + p m (M.run p initial m) i) :
    ∀ t ≥ m + 1, M.Tipped (M.run p initial t) i ∧ ¬ M.Safe (M.run p initial t) := by
  have hit : M.Tipped (M.run p initial (m + 1)) i := (M.tipped_step_iff ..).2 overshoot
  intro t ht
  have stuck := M.irreversible_tipping_trap hit t ht
  exact ⟨stuck, fun safe => M.safe_excludes_tipping safe i stuck⟩

/-- Exact post-collapse accounting over an arbitrary number of generations. -/
theorem pressure_after_tip (hit : M.Tipped (M.run p initial m) i) (n : ℕ) :
    M.run p initial (m + n) i = M.run p initial m i +
      ∑ j ∈ Finset.range n, p (m + j) (M.run p initial (m + j)) i := by
  induction n with
  | zero => simp
  | succ n ih =>
    have still := M.irreversible_tipping_trap hit (m + n) (Nat.le_add_right ..)
    rw [Nat.add_succ, run, M.step_of_tipped _ still, ih, Finset.sum_range_succ, add_assoc]

/-- Restraint at the affected boundary freezes its pressure at the tipped level.
All other coordinates may still be exploited or recover. -/
theorem restraint_after_tip (hit : M.Tipped (M.run p initial m) i)
    (rest : ∀ t ≥ m, p t (M.run p initial t) i = 0) :
    ∀ t ≥ m, M.run p initial t i = M.run p initial m i ∧ M.Tipped (M.run p initial t) i := by
  intro t ht
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le ht
  refine ⟨?_, M.irreversible_tipping_trap hit _ (Nat.le_add_right ..)⟩
  rw [M.pressure_after_tip hit, Finset.sum_eq_zero (fun j _ => rest (m + j) (Nat.le_add_right ..)),
    add_zero]

end Irreversibility

section Viability

/-- A cap is imposed locally, only when the whole inherited state is safe. -/
def Capped (p : Policy k) : Prop :=
  ∀ t x, M.Safe x → ∀ i, p t x i ≤ M.regen x i

def StrictlyCapped (p : Policy k) : Prop :=
  ∀ t x, M.Safe x → ∀ i, p t x i < M.regen x i

theorem step_le_of_cap {x e : Profile k} (cap : ∀ i, e i ≤ M.regen x i) :
    M.step x e ≤ x := by
  intro i
  exact tsub_le_iff_right.mpr (add_le_add_right (cap i) _)

/-- Strict restraint lowers every positive pressure, up to the physical floor. -/
theorem step_lt_of_strict_cap {x e : Profile k} {i : Fin k} (pos : 0 < x i)
    (cap : e i < M.regen x i) : M.step x e i < x i := by
  by_cases enough : M.regen x i ≤ x i + e i
  · exact (tsub_lt_iff_right enough).2 (add_lt_add_right cap _)
  · simpa [step, tsub_eq_zero_of_le (le_of_not_ge enough)] using pos

/-- The local cap can be propagated indefinitely because the next state is safe. -/
theorem safe_for_all_generations {p : Policy k} (cap : M.Capped p) {x : Profile k}
    (initial : M.Safe x) : ∀ t, M.Safe (M.run p x t) := by
  intro t
  induction t with
  | zero => exact initial
  | succ t ih =>
    exact fun i => (M.step_le_of_cap (cap t _ ih) i).trans (ih i)

/-- Every generation inherits safe pressures, and later generations inherit
coordinatewise no more pressure than earlier ones. -/
theorem viability_under_strict_cap {p : Policy k} (cap : M.StrictlyCapped p)
    {x : Profile k} (initial : M.Safe x) :
    (∀ t, M.Safe (M.run p x t)) ∧ Antitone (M.run p x) := by
  have weak : M.Capped p := fun t y hy i => (cap t y hy i).le
  have safe := M.safe_for_all_generations weak initial
  exact ⟨safe, antitone_nat_of_succ_le fun t => M.step_le_of_cap (weak t _ (safe t))⟩

/-- A perpetual quota is a minimum delivery in each boundary-specific unit. -/
def Sustains (quota : Profile k) (p : Policy k) (x : Profile k) : Prop :=
  ∀ t, M.Safe (M.run p x t) ∧ quota ≤ p t (M.run p x t)

/-- The viability kernel contains the states from which some policy can supply
the quota and pass on a safe state at every generation. -/
def viabilityKernel (quota : Profile k) : Set (Profile k) :=
  {x | ∃ p, M.Sustains quota p x}

/-- Restarting at an intermediate date uses the original policy's calendar. -/
theorem run_restart (p : Policy k) (x : Profile k) (t n : ℕ) :
    M.run (fun j => p (t + j)) (M.run p x t) n = M.run p x (t + n) := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    exact congrArg (fun y => M.step y (p (t + n) y)) ih

/-- Each generation on a viable path inherits a state in the same quota kernel. -/
theorem kernel_invariance {quota x : Profile k} {p : Policy k} (live : M.Sustains quota p x)
    (t : ℕ) : M.run p x t ∈ M.viabilityKernel quota := by
  refine ⟨fun j => p (t + j), fun n => ?_⟩
  simpa only [M.run_restart] using live (t + n)

/-- If the quota fits renewal throughout the safe space, the entire safe space
is the kernel. Constant delivery of the quota is a constructive witness. -/
theorem kernel_eq_safe_of_quota_le {quota : Profile k}
    (fits : ∀ x, M.Safe x → quota ≤ M.regen x) :
    M.viabilityKernel quota = {x | M.Safe x} := by
  ext x
  constructor
  · rintro ⟨p, live⟩
    exact (live 0).1
  · intro safe
    let p : Policy k := fun _ _ => quota
    have capped : M.Capped p := fun _ y hy => fits y hy
    exact ⟨p, fun t => ⟨M.safe_for_all_generations capped safe t, le_rfl⟩⟩

/-- The safe space is exactly the viability kernel when restraint is available. -/
theorem kernel_zero : M.viabilityKernel 0 = {x | M.Safe x} :=
  M.kernel_eq_safe_of_quota_le fun _ _ _ => zero_le

/-- A higher delivery requirement can only reduce the viable set. -/
theorem kernel_antitone : Antitone M.viabilityKernel := by
  intro small large h x
  rintro ⟨p, live⟩
  exact ⟨p, fun t => ⟨(live t).1, h.trans (live t).2⟩⟩

/-- A perpetual quota cannot exceed a uniform upper bound on safe renewal.
A positive shortfall accumulates until pressure exhausts the finite ceiling. -/
theorem quota_le_of_mem_kernel {quota x : Profile k} (viable : x ∈ M.viabilityKernel quota)
    (i : Fin k) {g : ℝ≥0} (bound : ∀ y, M.Safe y → M.regen y i ≤ g) : quota i ≤ g := by
  obtain ⟨p, live⟩ := viable
  have budget (n : ℕ) :
      (M.run p x n i : ℝ) + quota i ≤ (M.run p x (n + 1) i : ℝ) + g := by
    let y := M.run p x n
    have account : y i + p n y i ≤ M.step y (p n y) i + M.regen y i :=
      tsub_le_iff_right.mp (le_refl (M.step y (p n y) i))
    have h : y i + quota i ≤ M.run p x (n + 1) i + g :=
      (add_le_add_right ((live n).2 i) _).trans
        (account.trans (add_le_add_right (bound y (live n).1) _))
    exact_mod_cast h
  have drift (n : ℕ) : (n : ℝ) * ((quota i : ℝ) - g) ≤ (M.run p x n i : ℝ) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul]
      linarith only [ih, budget n]
  by_contra! above
  have gap : 0 < (quota i : ℝ) - g := sub_pos.mpr (by exact_mod_cast above)
  obtain ⟨n, hn⟩ := exists_nat_gt ((M.ceiling i : ℝ) / ((quota i : ℝ) - g))
  have safe : (M.run p x n i : ℝ) ≤ M.ceiling i := (live n).1 i
  exact (not_lt_of_ge ((drift n).trans safe)) ((div_lt_iff₀ gap).mp hn)

end Viability

end BoundarySystem

namespace TwoBoundaries

/-- Both pressures have ceiling two and tip four. A healthy partner supports
three units of renewal. A partner above its safe ceiling supports just one. -/
def system : BoundarySystem 2 where
  ceiling := fun _ => 2
  tip := fun _ => 4
  ceiling_lt_tip := fun _ => by norm_num
  regen := fun x i => if 4 < x i then 0 else if 2 < x i.rev then 1 else 3
  collapse := by intro x i h; simp [h]

/-- Start at the safe ceiling in both coordinates. -/
def initial : Profile 2 := ![2, 2]

theorem initial_safe : system.Safe initial := by
  intro i
  fin_cases i <;> norm_num [system, initial]

/-- Renewal is constant on the safe square, so two units per coordinate yield a
strictly capped, positive delivery to every generation. -/
theorem safe_regen {x : Profile 2} (hx : system.Safe x) (i : Fin 2) :
    system.regen x i = 3 := by
  have hi : x i ≤ 2 := hx i
  have hj : x i.rev ≤ 2 := hx i.rev
  simp [system, not_lt_of_ge (hi.trans (by norm_num : (2 : ℝ≥0) ≤ 4)), not_lt_of_ge hj]

def steady : Policy 2 := fun _ _ _ => 2

theorem steady_viable {x : Profile 2} (hx : system.Safe x) :
    system.Sustains (fun _ => 2) steady x ∧ Antitone (system.run steady x) := by
  have cap : system.StrictlyCapped steady := by
    intro t y hy i
    rw [safe_regen hy i]
    norm_num [steady]
  obtain ⟨safe, decreasing⟩ := system.viability_under_strict_cap cap hx
  exact ⟨fun t => ⟨safe t, le_rfl⟩, decreasing⟩

/-- In this coupled system the largest perpetual quota is three in each
coordinate. At equality the constant quota uses all available renewal. -/
theorem viable_quota_iff (x quota : Profile 2) :
    x ∈ system.viabilityKernel quota ↔ system.Safe x ∧ ∀ i, quota i ≤ 3 := by
  constructor
  · intro viable
    refine ⟨?_, fun i => system.quota_le_of_mem_kernel viable i
      (fun _ hy => (safe_regen hy i).le)⟩
    obtain ⟨_, live⟩ := viable
    exact (live 0).1
  · rintro ⟨safe, fits⟩
    rw [system.kernel_eq_safe_of_quota_le (quota := quota) (fun y hy i => ?_)]
    · exact safe
    · rw [safe_regen hy i]
      exact fits i

/-- A single pulse affects the first extraction only. The second extraction
remains three units per generation, the renewal rate of the intact pair. -/
def pulse : Policy 2 := fun t _ => ![if t = 0 then 6 else 0, 3]

private theorem pulse_states :
    system.run pulse initial 1 = ![5, 2] ∧
    system.run pulse initial 2 = ![5, 4] ∧
    system.run pulse initial 3 = ![5, 6] := by
  have step (x e y : Profile 2) (h₀ : system.step x e 0 = y 0)
      (h₁ : system.step x e 1 = y 1) : system.step x e = y := by
    funext i
    fin_cases i <;> assumption
  have first : system.run pulse initial 1 = ![5, 2] := by
    apply step <;> norm_num [BoundarySystem.run, system, initial, pulse, BoundarySystem.step, Fin.rev] <;>
      exact tsub_eq_of_eq_add (by norm_num)
  have second : system.run pulse initial 2 = ![5, 4] := by
    rw [BoundarySystem.run, first]
    apply step <;> norm_num [system, pulse, BoundarySystem.step, Fin.rev]
    exact tsub_eq_of_eq_add (by norm_num)
  have third : system.run pulse initial 3 = ![5, 6] := by
    rw [BoundarySystem.run, second]
    apply step <;> norm_num [system, pulse, BoundarySystem.step, Fin.rev]
    exact tsub_eq_of_eq_add (by norm_num)
  exact ⟨first, second, third⟩

/-- The first pressure remains five under restraint. The other boundary reaches
four and then tips, although its extraction schedule never changes. -/
theorem delayed_cascade :
    (∀ t ≥ 1, system.run pulse initial t 0 = 5) ∧
    system.run pulse initial 2 1 = system.tip 1 ∧
    ∀ t ≥ 3, system.Tipped (system.run pulse initial t) 1 := by
  obtain ⟨first, second, third⟩ := pulse_states
  have h₀ : system.Tipped (system.run pulse initial 1) 0 := by
    rw [first]; norm_num [BoundarySystem.Tipped, system]
  have h₁ : system.Tipped (system.run pulse initial 3) 1 := by
    rw [third]; norm_num [BoundarySystem.Tipped, system]
  refine ⟨?_, by rw [second]; rfl, system.irreversible_tipping_trap h₁⟩
  intro t ht
  have rest (n : ℕ) (hn : 1 ≤ n) : pulse n (system.run pulse initial n) 0 = 0 := by
    simp [pulse, show n ≠ 0 by omega]
  rw [(system.restraint_after_tip h₀ rest t ht).1, first]
  rfl

/-- With the first pulse removed, keeping the very same second extraction at
three units is safe indefinitely. The second crossing requires the coupling. -/
theorem safe_without_pulse :
    ∀ t, system.Safe (system.run (fun _ _ => ![0, 3]) initial t) := by
  apply system.safe_for_all_generations _ initial_safe
  intro t x hx i
  rw [safe_regen hx i]
  fin_cases i <;> norm_num

/-- Landing exactly at the tipping threshold still permits recovery. -/
theorem equality_can_recover :
    let x : Profile 2 := ![4, 2]
    x 0 = system.tip 0 ∧ ¬ system.Safe x ∧ system.Safe (system.step x 0) := by
  dsimp only
  refine ⟨rfl, fun h => ?_, ?_⟩
  · have bad := h 0
    norm_num [system] at bad
  · intro i
    fin_cases i <;> norm_num [BoundarySystem.step, system, Fin.rev]

/-- A strict aggregate cap can hide an irreversible local overshoot. Here the
coordinates use a common unit, so their extraction and renewal can be summed. -/
theorem aggregate_cap_can_tip :
    ∃ e : Profile 2, (∑ i, e i) < (∑ i, system.regen initial i) ∧
      ∀ t ≥ 1, system.Tipped
        (system.run (fun n _ => if n = 0 then e else 0) initial t) 0 := by
  let e : Profile 2 := ![11 / 2, 0]
  refine ⟨e, ?_, ?_⟩
  · norm_num [Fin.sum_univ_two, safe_regen initial_safe, e]
  · apply system.irreversible_tipping_trap (m := 1)
    apply (system.tipped_step_iff ..).2
    norm_num [BoundarySystem.run, e, initial, system, Fin.rev]

end TwoBoundaries

end

end DDF.DeepReality.PlanetaryBoundariesAndSustainability
