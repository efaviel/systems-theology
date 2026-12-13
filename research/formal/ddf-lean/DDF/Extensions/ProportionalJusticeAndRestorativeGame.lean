import DDF.Foundations.AgencyChoiceAndIncentives
import DDF.Reality.JusticeRedressAndFinality

/-!
# Proportional sanctions and restorative mechanisms

A culpable act sets a ceiling on a public sanction. An inspection game determines
whether that sanction changes conduct. A separate stock of goods funds victim
redress, and an occurrence-specific ledger records releases. The sanction assessment,
redress, and reconciliation read the same verdict for the named offender and event.
Probabilities refer to a single period.
-/

namespace DDF.Extensions.ProportionalJusticeAndRestorativeGame

open DDF.Foundations.AgencyChoiceAndIncentives
open DDF.Reality.JusticeRedressAndFinality

noncomputable section

abbrev Chance := Set.Icc (0 : ℝ) 1

/-- A sanction is measured in the units of the adjudicated gravity. -/
def WithinDesert (act : AssessedAct) (sanction : ℝ) : Prop :=
  0 ≤ sanction ∧ sanction ≤ (act.liability : ℝ)

/-- A common retributive tariff charges the same fraction of adjudicated liability
in each case. The unit interval permits mitigation up to the full assessment. -/
def CommonTariff {I : Type*} (acts : I → AssessedAct) (sanctions : I → ℝ) : Prop :=
  ∃ rate : Chance, ∀ i, sanctions i = (rate : ℝ) * (acts i).liability

/-- Pairwise cross multiplication tests a common tariff without dividing by the
gravity of an innocent subject. This includes populations with zero total liability. -/
theorem commonTariff_iff {I : Type*} (acts : I → AssessedAct) (s : I → ℝ) :
    CommonTariff acts s ↔ (∀ i, WithinDesert (acts i) (s i)) ∧
      ∀ i j, s i * (acts j).liability = s j * (acts i).liability := by
  constructor
  · rintro ⟨rate, hr⟩
    constructor
    · intro i
      rw [hr i]
      exact ⟨mul_nonneg rate.property.1 (Nat.cast_nonneg _),
        by simpa using mul_le_mul_of_nonneg_right rate.property.2 (Nat.cast_nonneg (acts i).liability)⟩
    · intro i j
      rw [hr i, hr j]
      ring
  · rintro ⟨bounds, pairs⟩
    by_cases pos : ∃ j, 0 < ((acts j).liability : ℝ)
    · obtain ⟨j, hj⟩ := pos
      refine ⟨⟨s j / (acts j).liability, div_nonneg (bounds j).1 hj.le,
        (div_le_one hj).2 (bounds j).2⟩, ?_⟩
      intro i
      change s i = s j / (acts j).liability * (acts i).liability
      rw [div_mul_eq_mul_div, eq_div_iff hj.ne']
      exact pairs i j
    · refine ⟨⟨0, le_rfl, zero_le_one⟩, ?_⟩
      intro i
      have h := le_of_not_gt (fun hi => pos ⟨i, hi⟩)
      exact (le_antisymm ((bounds i).2.trans h) (bounds i).1).trans (zero_mul _).symm

/-- Two positive sanctions can respect both individual ceilings and the strict
gravity ranking, yet charge different fractions of the two liabilities. -/
theorem increasing_caps_can_violate_common_tariff :
    ∃ (acts : Bool → AssessedAct) (s : Bool → ℝ),
      0 < (acts false).liability ∧ (acts false).liability < (acts true).liability ∧
      0 < s false ∧ s false < s true ∧ (∀ i, WithinDesert (acts i) (s i)) ∧
      ¬ CommonTariff acts s := by
  let acts (i : Bool) : AssessedAct := ⟨.subject, true, if i then 2 else 1⟩
  let s (i : Bool) : ℝ := if i then 3 / 2 else 1
  refine ⟨acts, s, by decide, by decide, by norm_num [s], by norm_num [s], ?_, ?_⟩
  · intro i
    cases i <;> norm_num [acts, s, WithinDesert, AssessedAct.liability]
  · intro h
    have eq := ((commonTariff_iff acts s).1 h).2 false true
    norm_num [acts, s, AssessedAct.liability] at eq

inductive Conduct
  | abstain | offend
  deriving DecidableEq

/-- Conditional sanction probabilities under inspection, a private gain from
offending, and the inspector's cost and gross benefit of inspecting an offense.
The gross benefit is an institutional payoff independent of fine revenue. -/
structure AuditGame where
  hitRate : Chance
  falseRate : Chance
  gain : ℝ
  cost : ℝ
  value : ℝ
  gain_pos : 0 < gain
  cost_pos : 0 < cost
  value_pos : 0 < value

namespace AuditGame

variable (g : AuditGame)

/-- Expected extra sanction for offending rather than abstaining, given inspection. -/
def exposure (s : ℝ) : ℝ := ((g.hitRate : ℝ) - g.falseRate) * s

def payoff (s q : ℝ) : Conduct → ℝ
  | .abstain => -(q * g.falseRate * s)
  | .offend => g.gain - q * g.hitRate * s

theorem payoff_difference (s q : ℝ) :
    g.payoff s q .offend - g.payoff s q .abstain = g.gain - q * g.exposure s := by
  unfold payoff exposure
  ring

/-- Abstention strictly dominates against every inspection rate in the promised range. -/
def Deters (s : ℝ) (floor : Chance) : Prop :=
  StrictDominance (fun a (q : Set.Icc (floor : ℝ) 1) => g.payoff s q.val a) .abstain

theorem deters_iff (s : ℝ) (floor : Chance) :
    g.Deters s floor ↔ g.gain < (floor : ℝ) * g.exposure s := by
  constructor
  · intro h
    have hw := h ⟨floor.val, le_rfl, floor.property.2⟩ .offend (by decide)
    linarith [g.payoff_difference s floor.val]
  · intro h
    have hx : 0 < g.exposure s := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonneg_of_nonpos floor.property.1 hn))
        (g.gain_pos.trans h)
    intro q a ha
    cases a with
    | abstain => exact (ha rfl).elim
    | offend =>
      have hq := mul_le_mul_of_nonneg_right q.property.1 hx.le
      change g.payoff s q.val .offend < g.payoff s q.val .abstain
      linarith [g.payoff_difference s q.val]

/-- The upper desert bound is a complete feasibility test, even for an
uninformative or perversely discriminating inspection technology. -/
theorem capped_deterrence_iff (act : AssessedAct) (floor : Chance) :
    (∃ s, WithinDesert act s ∧ g.Deters s floor) ↔
      g.gain < (floor : ℝ) * g.exposure act.liability := by
  constructor
  · rintro ⟨s, ⟨hs, hcap⟩, hd⟩
    have h := (g.deters_iff s floor).1 hd
    unfold exposure at h ⊢
    rw [← mul_assoc] at h ⊢
    have hc : 0 < (floor : ℝ) * ((g.hitRate : ℝ) - g.falseRate) := by
      by_contra! hn
      exact (not_lt_of_ge (mul_nonpos_of_nonpos_of_nonneg hn hs)) (g.gain_pos.trans h)
    exact lt_of_lt_of_le h (mul_le_mul_of_nonneg_left hcap hc.le)
  · intro h
    exact ⟨act.liability, ⟨Nat.cast_nonneg _, le_rfl⟩, (g.deters_iff _ _).2 h⟩

/-- Equal expected private payoffs at the lowest legal rate permit offending. -/
theorem binding_floor_tie {s : ℝ} {floor : Chance}
    (h : g.gain = (floor : ℝ) * g.exposure s) :
    g.payoff s floor .offend = g.payoff s floor .abstain ∧ ¬ g.Deters s floor := by
  refine ⟨?_, fun hd => (g.deters_iff s floor).1 hd |>.ne h⟩
  linarith [g.payoff_difference s floor]

end AuditGame

/-- Maximizing expected payoff on the entire interval after subtracting the
constant payoff of the first pure action. The slope is the second action's advantage. -/
def BestMix (slope : ℝ) (x : Chance) : Prop :=
  ∀ y : Chance, (y : ℝ) * slope ≤ (x : ℝ) * slope

theorem bestMix_iff (slope : ℝ) (x : Chance) :
    BestMix slope x ↔ (0 < (x : ℝ) → 0 ≤ slope) ∧ ((x : ℝ) < 1 → slope ≤ 0) := by
  constructor
  · intro h
    constructor
    · intro hx
      have h0 := h ⟨0, le_rfl, zero_le_one⟩
      change 0 * slope ≤ (x : ℝ) * slope at h0
      rw [zero_mul] at h0
      exact nonneg_of_mul_nonneg_right h0 hx
    · intro hx
      have h1 := h ⟨1, zero_le_one, le_rfl⟩
      change 1 * slope ≤ (x : ℝ) * slope at h1
      by_contra! hp
      exact (mul_lt_mul_of_pos_right hx hp).not_ge h1
  · rintro ⟨h0, h1⟩ y
    rcases lt_trichotomy slope 0 with hn | hz | hp
    · have hx := le_of_not_gt (fun h => hn.not_ge (h0 h))
      exact mul_le_mul_of_nonpos_right (hx.trans y.property.1) hn.le
    · simp [hz]
    · have hx := le_of_not_gt (fun h => hp.not_ge (h1 h))
      exact mul_le_mul_of_nonneg_right (y.property.2.trans hx) hp.le

namespace AuditGame

variable (g : AuditGame)

/-- A Nash pair consists of the offense probability and the inspection probability.
The inspector earns zero from abstaining and pays the cost of each inspection. -/
def Equilibrium (s : ℝ) (p q : Chance) : Prop :=
  BestMix (g.gain - (q : ℝ) * g.exposure s) p ∧ BestMix ((p : ℝ) * g.value - g.cost) q

private theorem optimal_endpoints {d : ℝ} {x : Chance} (h : BestMix d x) :
    (d < 0 → (x : ℝ) = 0) ∧ (0 < d → (x : ℝ) = 1) := by
  obtain ⟨a, b⟩ := (bestMix_iff d x).1 h
  exact ⟨fun hd => le_antisymm (le_of_not_gt fun hx => hd.not_ge (a hx)) x.property.1,
    fun hd => le_antisymm x.property.2 (le_of_not_gt fun hx => hd.not_ge (b hx))⟩

/-- With costly discretionary inspection, universal abstention cannot be a Nash outcome. -/
theorem equilibrium_offense_pos {s p q} (h : g.Equilibrium s p q) : 0 < (p : ℝ) := by
  by_contra! hn
  have hp := le_antisymm hn p.property.1
  have hq := (optimal_endpoints h.2).1 (by rw [hp]; linarith [g.cost_pos])
  have hone := (optimal_endpoints h.1).2 (by rw [hq]; linarith [g.gain_pos])
  linarith

/-- In the interior regime, unilateral deviations identify both mixing probabilities. -/
theorem mixed_equilibrium_iff {s : ℝ} (worth : g.cost < g.value) (effective : g.gain < g.exposure s)
    (p q : Chance) : g.Equilibrium s p q ↔
      (p : ℝ) = g.cost / g.value ∧ (q : ℝ) = g.gain / g.exposure s := by
  have hx := g.gain_pos.trans effective
  constructor
  · intro h
    have balance : g.gain - (q : ℝ) * g.exposure s = 0 := by
      rcases lt_trichotomy (g.gain - (q : ℝ) * g.exposure s) 0 with neg | eq | pos
      · exact ((g.equilibrium_offense_pos h).ne' ((optimal_endpoints h.1).1 neg)).elim
      · exact eq
      · have hp := (optimal_endpoints h.1).2 pos
        have hq := (optimal_endpoints h.2).2 (by rw [hp]; linarith)
        rw [hq, one_mul] at pos
        linarith
    have qeq := (eq_div_iff hx.ne').2 (by linarith : (q : ℝ) * g.exposure s = g.gain)
    obtain ⟨lower, upper⟩ := (bestMix_iff _ _).1 h.2
    have l := lower (qeq ▸ div_pos g.gain_pos hx)
    have u := upper (qeq ▸ (div_lt_one hx).2 effective)
    exact ⟨(eq_div_iff g.value_pos.ne').2 (by linarith), qeq⟩
  · rintro ⟨pbal, qbal⟩
    have hp := (eq_div_iff g.value_pos.ne').1 pbal
    have hq := (eq_div_iff hx.ne').1 qbal
    simp [Equilibrium, hp, hq, BestMix]

theorem exists_unique_mixed_equilibrium {s : ℝ} (worth : g.cost < g.value)
    (effective : g.gain < g.exposure s) : ∃! z : Chance × Chance, g.Equilibrium s z.1 z.2 := by
  have hx := g.gain_pos.trans effective
  let p : Chance := ⟨_, (div_pos g.cost_pos g.value_pos).le, ((div_lt_one g.value_pos).2 worth).le⟩
  let q : Chance := ⟨_, (div_pos g.gain_pos hx).le, ((div_lt_one hx).2 effective).le⟩
  refine ⟨(p, q), (g.mixed_equilibrium_iff worth effective p q).2 ⟨rfl, rfl⟩, ?_⟩
  intro z hz
  obtain ⟨a, b⟩ := (g.mixed_equilibrium_iff worth effective _ _).1 hz
  exact Prod.ext (Subtype.ext a) (Subtype.ext b)

/-- At the exact sanction threshold, inspection is certain, while a whole interval
of offense probabilities sustains inspection. -/
theorem threshold_equilibrium_iff {s : ℝ} (worth : g.cost < g.value)
    (tie : g.exposure s = g.gain) (p q : Chance) :
    g.Equilibrium s p q ↔ g.cost ≤ (p : ℝ) * g.value ∧ (q : ℝ) = 1 := by
  constructor
  · intro h
    have full : (q : ℝ) = 1 := by
      by_contra hn
      have low := lt_of_le_of_ne q.property.2 hn
      have hp := (optimal_endpoints h.1).2 (by
        rw [tie]
        linarith [mul_lt_mul_of_pos_right low g.gain_pos])
      exact hn ((optimal_endpoints h.2).2 (by rw [hp]; linarith))
    have lower := ((bestMix_iff _ _).1 h.2).1 (full ▸ zero_lt_one)
    exact ⟨by linarith, full⟩
  · rintro ⟨hp, hq⟩
    constructor
    · simp [hq, tie, BestMix]
    · intro y
      rw [hq]
      exact mul_le_mul_of_nonneg_right y.property.2 (sub_nonneg.mpr hp)

/-- Inspection that costs more than its maximum gross return collapses the game
to certain offense and zero inspection for every sanction. -/
theorem expensive_inspection_iff {s : ℝ} (costly : g.value < g.cost) (p q : Chance) :
    g.Equilibrium s p q ↔ (p : ℝ) = 1 ∧ (q : ℝ) = 0 := by
  constructor
  · intro h
    have hq := (optimal_endpoints h.2).1 (by
      linarith [mul_le_mul_of_nonneg_right p.property.2 g.value_pos.le])
    exact ⟨(optimal_endpoints h.1).2 (by rw [hq]; linarith [g.gain_pos]), hq⟩
  · rintro ⟨hp, hq⟩
    rw [Equilibrium, bestMix_iff, bestMix_iff, hp, hq]
    simp [g.gain_pos.le, costly.le]

/-- At break-even inspection cost, the inspector may mix at any rate that leaves
certain offense optimal. The interval always includes zero. -/
theorem break_even_inspection_iff {s : ℝ} (tie : g.cost = g.value) (p q : Chance) :
    g.Equilibrium s p q ↔ (p : ℝ) = 1 ∧ (q : ℝ) * g.exposure s ≤ g.gain := by
  constructor
  · intro h
    have hp : (p : ℝ) = 1 := by
      by_contra hn
      have low := mul_lt_mul_of_pos_right (lt_of_le_of_ne p.property.2 hn) g.value_pos
      have hq := (optimal_endpoints h.2).1 (by rw [tie]; linarith)
      exact hn ((optimal_endpoints h.1).2 (by rw [hq]; linarith [g.gain_pos]))
    exact ⟨hp, sub_nonneg.mp (((bestMix_iff _ _).1 h.1).1 (hp ▸ zero_lt_one))⟩
  · rintro ⟨hp, hg⟩
    rw [Equilibrium, bestMix_iff, bestMix_iff, hp, tie]
    simp [sub_nonneg.mpr hg]

/-- Even certain inspection gives an insufficient sanction in this regime. -/
theorem insufficient_exposure_iff {s : ℝ} (worth : g.cost < g.value)
    (weak : g.exposure s < g.gain) (p q : Chance) :
    g.Equilibrium s p q ↔ (p : ℝ) = 1 ∧ (q : ℝ) = 1 := by
  have adv : (q : ℝ) * g.exposure s < g.gain := by
    by_cases hx : 0 ≤ g.exposure s
    · exact lt_of_le_of_lt (by simpa using mul_le_mul_of_nonneg_right q.property.2 hx) weak
    · exact lt_of_le_of_lt (mul_nonpos_of_nonneg_of_nonpos q.property.1 (le_of_not_ge hx)) g.gain_pos
  constructor
  · intro h
    have hp := (optimal_endpoints h.1).2 (sub_pos.mpr adv)
    exact ⟨hp, (optimal_endpoints h.2).2 (by rw [hp]; linarith)⟩
  · rintro ⟨hp, hq⟩
    rw [Equilibrium, bestMix_iff, bestMix_iff, hp, hq]
    simp [weak.le, worth.le]

/-- Increasing an effective sanction strictly lowers equilibrium inspection.
The equilibrium incidence of offense stays fixed. -/
theorem stronger_exposure_reduces_inspection {s t : ℝ} (worth : g.cost < g.value)
    (effective : g.gain < g.exposure s) (increase : g.exposure s < g.exposure t)
    {p q p' q' : Chance} (first : g.Equilibrium s p q) (second : g.Equilibrium t p' q') :
    p' = p ∧ (q' : ℝ) < q := by
  obtain ⟨hp, hq⟩ := (g.mixed_equilibrium_iff worth effective _ _).1 first
  obtain ⟨hp', hq'⟩ := (g.mixed_equilibrium_iff worth (effective.trans increase) _ _).1 second
  exact ⟨Subtype.ext (hp'.trans hp.symm), hq' ▸ hq ▸
    div_lt_div_of_pos_left g.gain_pos (g.gain_pos.trans effective) increase⟩

/-- A positive gravity on someone else's act or on a nonculpable act supplies no
sanction capacity. For the subject's culpable act, the test uses its full gravity. -/
theorem attributed_deterrence_iff (a : AssessedAct) (floor : Chance) :
    (∃ s, WithinDesert a s ∧ g.Deters s floor) ↔
      a.author = .subject ∧ a.culpable = true ∧ g.gain < (floor : ℝ) * g.exposure a.gravity := by
  rw [g.capped_deterrence_iff]
  by_cases h : a.author = .subject ∧ a.culpable = true
  · simp [AssessedAct.liability, h.1, h.2]
  · simp [AssessedAct.liability, h, exposure, g.gain_pos.not_gt, ← and_assoc]

end AuditGame

section Funding

variable {P E G C R : Type*}

/-- A physical shipment cannot reuse the same units on distinct losses, even when
the recipients, goods, and amounts coincide. -/
theorem complete_redress_stock_bound (losses : Finset (VictimLoss P E G C))
    {verdict : Verdict P E} {r : Redress P E G C R}
    (complete : ∀ l ∈ losses, EffectiveRedress verdict l r) :
    ∑ l ∈ losses, l.required ≤ r.quantity := by
  classical
  have backed (i : ↥losses) : ∃ k : RemedyClaim P E G C R,
      k.wrong = i.val ∧ i.val.required ≤ r.credit k := by
    obtain ⟨_, k, _, hk, funded⟩ := complete i i.property .addressesDeprivation
    exact ⟨k, hk, funded⟩
  choose k hkey hcredit using backed
  have inj : Function.Injective k := fun i j eq => Subtype.ext
    ((hkey i).symm.trans ((congrArg Claim.wrong eq).trans (hkey j)))
  calc
    ∑ l ∈ losses, l.required = ∑ i ∈ losses.attach, i.val.required := (Finset.sum_attach ..).symm
    _ ≤ ∑ i ∈ losses.attach, r.credit (k i) := Finset.sum_le_sum fun i _ => hcredit i
    _ = ∑ c ∈ losses.attach.image k, r.credit c := (Finset.sum_image inj.injOn).symm
    _ ≤ r.quantity := r.budget _

/-- Physical and institutional terms held fixed while allocating a single shipment. -/
structure DeliveryTerms (P E G C : Type*) where
  recipient : P
  good : G
  stock : ℕ
  usable : P → G → Prop
  choices : P → Set C
  verdict : Verdict P E

namespace DeliveryTerms

variable (t : DeliveryTerms P E G C)

/-- A feasible allocation supplies a credit function obeying the imported stock
constraint on every finite set of occurrences. -/
def CanComplete (R : Type*) (losses : Finset (VictimLoss P E G C)) : Prop :=
  ∃ (credit : RemedyClaim P E G C R → ℕ)
    (budget : ∀ cs : Finset _, ∑ c ∈ cs, credit c ≤ t.stock),
    ∀ l ∈ losses, EffectiveRedress t.verdict l
      ⟨t.recipient, t.good, t.stock, credit, budget, t.usable, t.choices⟩

/-- Exact feasibility for arbitrary finite demands and remedy types, including
empty ones. A canonical allocation assigns one occurrence to each distinct loss. -/
theorem canComplete_iff (R : Type*) (losses : Finset (VictimLoss P E G C)) :
    t.CanComplete R losses ↔
      (∑ l ∈ losses, l.required) ≤ t.stock ∧ (losses.Nonempty → Nonempty R) ∧
      ∀ l ∈ losses, t.recipient = l.wrong.victim ∧ t.good = l.deprivedGood ∧
        t.usable l.wrong.victim l.deprivedGood ∧ TruthfulCondemnation t.verdict l.wrong ∧
        l.lostChoice ∈ t.choices l.wrong.victim := by
  classical
  constructor
  · rintro ⟨credit, budget, all⟩
    refine ⟨complete_redress_stock_bound losses all, ?_, ?_⟩
    · rintro ⟨l, hl⟩
      obtain ⟨_, k, _⟩ := all l hl .addressesDeprivation
      exact ⟨k.remedy⟩
    · intro l hl
      exact ⟨all l hl .reachesVictim, (all l hl .addressesDeprivation).1,
        all l hl .receivable, all l hl .condemnsWrong, all l hl .restoresAgency⟩
  · rintro ⟨enough, remedies, fit⟩
    by_cases inhabited : losses.Nonempty
    · obtain ⟨remedy⟩ := remedies inhabited
      let key (l : VictimLoss P E G C) : RemedyClaim P E G C R := ⟨l.wrong.victim, l, remedy, 0⟩
      have inj : Function.Injective key := fun _ _ h => congrArg Claim.wrong h
      let credit (k : RemedyClaim P E G C R) := if k ∈ losses.image key then k.wrong.required else 0
      have budget (cs : Finset _) : ∑ c ∈ cs, credit c ≤ t.stock := by
        calc
          _ = ∑ c ∈ cs.filter (· ∈ losses.image key), c.wrong.required := by
            simp only [credit, Finset.sum_filter]
          _ ≤ ∑ c ∈ losses.image key, c.wrong.required :=
            Finset.sum_le_sum_of_subset fun _ hc => (Finset.mem_filter.mp hc).2
          _ = ∑ l ∈ losses, l.required := Finset.sum_image inj.injOn
          _ ≤ _ := enough
      refine ⟨credit, budget, ?_⟩
      intro l hl cond
      obtain ⟨person, good, usable, verdict, choice⟩ := fit l hl
      cases cond with
      | reachesVictim => exact person
      | addressesDeprivation =>
        exact ⟨good, key l, rfl, rfl, by simp [credit, key, hl]⟩
      | receivable => exact usable
      | condemnsWrong => exact verdict
      | restoresAgency => exact choice
    · exact ⟨fun _ => 0, fun _ => by simp, fun l hl => (inhabited ⟨l, hl⟩).elim⟩

end DeliveryTerms

/-- Two unit injuries have the same parties and good but distinct events. Exactly
two units suffice. With no remedy type, even arbitrarily large stock cannot fund them. -/
theorem two_incident_funding_frontier (stock : ℕ) :
    let t : DeliveryTerms Bool Bool Bool Bool :=
      ⟨false, false, stock, fun _ _ => True, fun _ => Set.univ, Set.univ⟩
    let losses := ({deniedCare, repeatedLoss} : Finset _)
    (t.CanComplete Unit losses ↔ 2 ≤ stock) ∧ ¬ t.CanComplete Empty losses := by
  classical
  dsimp only
  simp [DeliveryTerms.canComplete_iff, deniedCare, repeatedLoss, TruthfulCondemnation,
    show Nonempty Unit from ⟨()⟩]

end Funding

/-! ## A signed choice between two remedies -/

/-- Independently variable safeguards for a fixed holder, incident, and pair of
distinct remedies. Each safeguard concerns a record the institution can inspect. -/
inductive WaiverSafeguard
  | signed | assented | understood | accurate | disclosed | offered | usable
  | unthreatened | authorized | primaryOwed | alternativeOwed | accessible
  deriving DecidableEq

variable {P E G C R : Type*}

abbrev WaiverTerms (P E G C R : Type*) :=
  Agreement (VictimLoss P E G C) (RemedyClaim P E G C R)

/-- The proposal identifies the signer and the exact occurrence even before signature. -/
def proposalRecord (w : WaiverRequest P E G C R) (terms : WaiverTerms P E G C R) :
    AssentRecord P E G C R where
  signer := w.signer
  incident := w.claim.wrong
  scope := {w.claim}
  incidentScoped := by rintro _ rfl; rfl
  terms := terms

/-- Signing is a dated register entry for these terms. The other observations read
the proposal and the ledger independently of whether anyone signed. -/
def WaiverSafeguard.Holds (l : AccountabilityLedger P E G C R) (w : WaiverRequest P E G C R)
    (terms : WaiverTerms P E G C R) : WaiverSafeguard → Prop
  | .signed => proposalRecord w terms ∈ l.signed w.date
  | .assented => terms.assented
  | .understood => terms.understood
  | .accurate => terms.disclosed ⊆ terms.facts
  | .disclosed => terms.material ∩ terms.facts ⊆ terms.disclosed
  | .offered => w.alternative ∈ terms.exits
  | .usable => w.alternative ∈ terms.usable
  | .unthreatened => w.alternative ∉ terms.reprisals
  | .authorized => w.claim ∈ l.waivable w.date
  | .primaryOwed => w.claim ∈ l.accounts.owed
  | .alternativeOwed => w.alternative ∈ l.accounts.owed
  | .accessible => w.alternative ∈ l.accessible w.date

namespace WaiverTrial

abbrev Key := RemedyClaim Bool Bool Bool Bool Bool

def key (alternative : Bool) : Key := ⟨false, deniedCare, alternative, 0⟩

def request : WaiverRequest Bool Bool Bool Bool Bool := ⟨0, false, key false, key true⟩

private def accounts (checks : Set WaiverSafeguard) : CaseLedger Bool Bool Bool Bool Bool where
  history := {(false, deniedCare)}
  nextOccurrence := 1
  issued := {key false, key true}
  discharged := {c | (c = key false ∧ .primaryOwed ∉ checks) ∨
    (c = key true ∧ .alternativeOwed ∉ checks)}
  recorded := by rintro _ (rfl | h); exact rfl; exact h ▸ rfl
  beforeNext := by rintro _ (rfl | h); decide; exact h ▸ Nat.zero_lt_one
  discharged_issued := by
    rintro _ (⟨rfl, _⟩ | ⟨rfl, _⟩)
    · exact Set.mem_insert _ _
    · exact Or.inr rfl

def terms (checks : Set WaiverSafeguard) : WaiverTerms Bool Bool Bool Bool Bool where
  facts := {deniedCare}
  material := {deniedCare}
  disclosed := {l | (l = deniedCare ∧ .disclosed ∈ checks) ∨
    (l = repeatedLoss ∧ .accurate ∉ checks)}
  understood := .understood ∈ checks
  assented := .assented ∈ checks
  exits := {c | c = key true ∧ .offered ∈ checks}
  usable := {c | c = key true ∧ .usable ∈ checks}
  reprisals := {c | c = key true ∧ .unthreatened ∉ checks}

private abbrev assent (checks : Set WaiverSafeguard) := proposalRecord request (terms checks)

/-- The verdict and physical deliveries may vary while the release is evaluated. -/
def ledger (checks : Set WaiverSafeguard) (s : DeliverySchedule Bool Bool Bool Bool Bool) :
    AccountabilityLedger Bool Bool Bool Bool Bool where
  accounts := accounts checks
  schedule := s
  signed _ := {e | e = assent checks ∧ .signed ∈ checks}
  waivable _ := {c | c = key false ∧ .authorized ∈ checks}
  accessible _ := {c | c = key true ∧ .accessible ∈ checks}

private theorem owed_at (checks : Set WaiverSafeguard) :
    (key false ∈ (accounts checks).owed ↔ .primaryOwed ∈ checks) ∧
    (key true ∈ (accounts checks).owed ↔ .alternativeOwed ∈ checks) := by
  have ne : key false ≠ key true := by decide
  simp [Ledger.owed, accounts, ne, ne.symm]

/-- Every safeguard can be read back from the trial, including the terms of an
unsigned proposal and the status of each occurrence. -/
theorem safeguard_iff (checks : Set WaiverSafeguard) (s : DeliverySchedule Bool Bool Bool Bool Bool)
    (k : WaiverSafeguard) : k.Holds (ledger checks s) request (terms checks) ↔ k ∈ checks := by
  classical
  have distinct : repeatedLoss ≠ deniedCare := by decide
  cases k with
  | accurate =>
    change ((terms checks).disclosed ⊆ {deniedCare}) ↔ _
    constructor
    · intro accurate
      by_contra bad
      exact distinct (accurate (show repeatedLoss ∈ (terms checks).disclosed from Or.inr ⟨rfl, bad⟩))
    · rintro accurate _ (⟨rfl, _⟩ | ⟨_, bad⟩)
      · rfl
      · exact (bad accurate).elim
  | disclosed =>
    change ({deniedCare} ∩ {deniedCare} ⊆ (terms checks).disclosed) ↔ _
    simp [terms, distinct.symm]
  | primaryOwed => exact (owed_at checks).1
  | alternativeOwed => exact (owed_at checks).2
  | _ => simp [WaiverSafeguard.Holds, ledger, assent, request, terms]

/-- On this live pair of occurrences, the full range of safeguard profiles is
available. An omission defeats certification even when every other safeguard holds. -/
theorem waiver_iff_all (checks : Set WaiverSafeguard) (s : DeliverySchedule Bool Bool Bool Bool Bool) :
    ScopedVoluntaryWaiver (ledger checks s) request ↔ ∀ k, k ∈ checks := by
  simp_rw [← safeguard_iff checks s]
  constructor
  · intro h
    obtain ⟨e, ⟨signed, offered, usable⟩, _, _, free⟩ := h.certified.approved
    obtain rfl : e = assent checks := signed.1
    intro k
    cases k with
    | signed => exact signed
    | assented => exact free.assent
    | understood => exact free.informed
    | accurate => exact free.truthful
    | disclosed => exact free.complete
    | offered => exact offered
    | usable => exact usable
    | unthreatened => exact Set.disjoint_left.mp free.noReprisal offered
    | authorized => exact h.certified.within rfl
    | primaryOwed => exact h.certified.outstanding rfl
    | alternativeOwed => exact h.owedAlternative
    | accessible => exact h.usableAlternative
  · intro all
    have free : (assent checks).terms.Free := by
      refine ⟨all .assented, all .understood, all .accurate, all .disclosed,
        ⟨key true, all .offered, all .usable⟩, Set.disjoint_left.mpr ?_⟩
      rintro _ ⟨rfl, _⟩
      exact all .unthreatened
    exact ⟨⟨⟨assent checks, ⟨all .signed, all .offered, all .usable⟩, rfl, rfl, free⟩,
      Set.singleton_subset_iff.mpr (all .authorized), by rintro _ rfl; rfl,
      Set.singleton_subset_iff.mpr (all .primaryOwed)⟩,
      rfl, rfl, rfl, by decide, all .alternativeOwed, all .accessible⟩

/-- The same register rejects a changed signer, a substituted occurrence, and a
substituted fallback. The records in this trial are available on every date. -/
theorem request_valid_iff (checks : Set WaiverSafeguard) (s : DeliverySchedule Bool Bool Bool Bool Bool)
    (w : WaiverRequest Bool Bool Bool Bool Bool) :
    ScopedVoluntaryWaiver (ledger checks s) w ↔
      w.signer = false ∧ w.claim = key false ∧ w.alternative = key true ∧ ∀ k, k ∈ checks := by
  have atDate {i j : ℕ} (h : ScopedVoluntaryWaiver (ledger checks s)
      ⟨i, false, key false, key true⟩) :
      ScopedVoluntaryWaiver (ledger checks s) ⟨j, false, key false, key true⟩ :=
    ⟨h.certified, h.victim, h.sameBearer, h.sameLoss, h.distinctRemedy, h.owedAlternative,
      h.usableAlternative⟩
  rcases w with ⟨date, signer, claim, alt⟩
  constructor
  · intro h
    have hc : claim = key false := (h.certified.within rfl).1
    have ha : alt = key true := h.usableAlternative.1
    subst claim
    subst alt
    have hs : signer = false := h.victim
    subst signer
    exact ⟨rfl, rfl, rfl, (waiver_iff_all checks s).1 (atDate h)⟩
  · rintro ⟨rfl, rfl, rfl, all⟩
    exact atDate ((waiver_iff_all checks s).2 all)

end WaiverTrial

/-! ## Joint outcomes for one incident -/

inductive ContactCondition
  | forgiveness | condemnation | consent | changedConduct | freeAffection | safety | contact
  deriving DecidableEq

def ContactCondition.Holds {wrong : Wrongdoing P E} (r : RelationalResponse wrong) :
    ContactCondition → Prop
  | .forgiveness => Forgiveness r
  | .condemnation => TruthfulCondemnation r.evidence.verdict wrong
  | .consent => wrong ∈ r.evidence.consent
  | .changedConduct => wrong ∈ r.evidence.changedConduct
  | .freeAffection => wrong ∈ r.evidence.freeAffection
  | .safety => wrong ∈ r.evidence.safeContact
  | .contact => wrong ∈ r.evidence.actualContact

/-- Forgiving removes precisely the vengeance obstacle. An unsafe meeting or a
missing consent record remains disqualifying after the victim forgives. -/
theorem reconciliation_before_and_after_forgiveness {wrong : Wrongdoing P E}
    (r : RelationalResponse wrong) :
    (SafeReconciliation r ↔ ∀ c : ContactCondition, c.Holds r) ∧
    (SafeReconciliation r.forgive ↔ ∀ c : ContactCondition, c ≠ .forgiveness → c.Holds r) := by
  have criterion (a : RelationalResponse wrong) :
      SafeReconciliation a ↔ ∀ c : ContactCondition, c.Holds a := by
    constructor
    · rintro ⟨f, v, c, d, aff, s, m⟩ cond
      cases cond <;> assumption
    · intro h
      exact ⟨h .forgiveness, h .condemnation, h .consent, h .changedConduct, h .freeAffection,
        h .safety, h .contact⟩
  have same (c : ContactCondition) (hc : c ≠ .forgiveness) : c.Holds r.forgive ↔ c.Holds r := by
    cases c with
    | forgiveness => exact (hc rfl).elim
    | _ => rfl
  refine ⟨criterion r, (criterion r.forgive).trans ?_⟩
  constructor
  · exact fun h c hc => (same c hc).1 (h c)
  · intro h c
    by_cases hc : c = .forgiveness
    · subst c
      exact (forgiveness_preserves_truth_and_boundaries r).1
    · exact (same c hc).2 (h c hc)

/-- The court assigns gravity by offender, victim, and event. The proposal terms
remain on file even when the dated signature register is empty. -/
structure Proceeding (P E G C R : Type*) where
  request : WaiverRequest P E G C R
  ledger : AccountabilityLedger P E G C R
  gravity : Wrongdoing P E → ℕ
  proposedTerms : WaiverTerms P E G C R
  sanction : ℝ
  game : AuditGame
  floor : Chance
  response : RelationalResponse request.claim.wrong.wrong
  commonVerdict : response.evidence.verdict = ledger.schedule.verdict

inductive Outcome
  | withinDesert | completeRedress | deterrence | voluntaryWaiver | safeReconciliation
  deriving DecidableEq

namespace Proceeding

variable (m : Proceeding P E G C R)

/-- The subject is the offender named by this incident. Its public verdict determines
culpability, and the same incident indexes the gravity used in the sanction ceiling. -/
def assessment : AssessedAct := by
  classical
  let wrong := m.request.claim.wrong.wrong
  exact ⟨.subject, decide (TruthfulCondemnation m.ledger.schedule.verdict wrong), m.gravity wrong⟩

open scoped Classical in
/-- Only the finding for this offender, victim, and event contributes liability. -/
theorem liability_eq : m.assessment.liability =
    (if m.request.claim.wrong.wrong ∈ m.ledger.schedule.verdict then
      m.gravity m.request.claim.wrong.wrong else 0) := by
  classical
  by_cases h : m.request.claim.wrong.wrong ∈ m.ledger.schedule.verdict <;>
    simp [assessment, AssessedAct.liability, TruthfulCondemnation, h]

/-- Completeness concerns effective delivery for the victim's loss on the decision
date. The waiver concerns an individual remedy occurrence for that loss. -/
def Holds : Outcome → Prop
  | .withinDesert => WithinDesert m.assessment m.sanction
  | .completeRedress => ∃ r ∈ m.ledger.schedule.delivered m.request.date,
      EffectiveRedress m.ledger.schedule.verdict m.request.claim.wrong r
  | .deterrence => m.game.Deters m.sanction m.floor
  | .voluntaryWaiver => ScopedVoluntaryWaiver m.ledger m.request
  | .safeReconciliation => SafeReconciliation m.response

theorem withinDesert_of_no_condemnation (absent :
    ¬ TruthfulCondemnation m.ledger.schedule.verdict m.request.claim.wrong.wrong) :
    m.Holds .withinDesert ↔ m.sanction = 0 := by
  change m.request.claim.wrong.wrong ∉ m.ledger.schedule.verdict at absent
  simp only [Holds, WithinDesert, m.liability_eq, ite_eq_right absent, Nat.cast_zero]
  exact ⟨fun h => le_antisymm h.2 h.1, fun h => ⟨h.ge, h.le⟩⟩

/-- A sanction that fits desert and strictly deters requires a finding on this incident. -/
theorem condemnation_of_desert_and_deterrence (bounded : m.Holds .withinDesert)
    (deters : m.Holds .deterrence) :
    TruthfulCondemnation m.ledger.schedule.verdict m.request.claim.wrong.wrong := by
  by_contra absent
  have zero := (m.withinDesert_of_no_condemnation absent).1 bounded
  have incentive := (m.game.deters_iff _ _).1 deters
  simp [zero, AuditGame.exposure, m.game.gain_pos.not_gt] at incentive

private theorem release_schedule (l : AccountabilityLedger P E G C R) (w : WaiverRequest P E G C R) :
    (l.release w).schedule = l.schedule := by
  by_cases h : ScopedVoluntaryWaiver l w
  · rw [release_of_valid l w h]
  · rw [invalid_release_inert l w h]

def afterRelease : Proceeding P E G C R :=
  {m with
    ledger := m.ledger.release m.request
    commonVerdict := by rw [release_schedule]; exact m.commonVerdict}

theorem afterRelease_assessment : m.afterRelease.assessment = m.assessment := by
  classical
  apply congrArg (fun v : Verdict P E =>
    (⟨.subject, decide (TruthfulCondemnation v m.request.claim.wrong.wrong),
      m.gravity m.request.claim.wrong.wrong⟩ : AssessedAct))
  exact congrArg DeliverySchedule.verdict (release_schedule m.ledger m.request)

/-- One can read a valid release from the change in the target occurrence's status. -/
theorem discharge_iff : m.Holds .voluntaryWaiver ↔ m.request.claim ∈ m.ledger.accounts.owed ∧
    m.request.claim ∉ m.afterRelease.ledger.accounts.owed := by
  constructor
  · intro h
    exact ⟨h.certified.outstanding rfl, (release_preserves_accountability _ _ h).2.1⟩
  · rintro ⟨before, after⟩
    by_contra invalid
    exact after (by simpa only [afterRelease, invalid_release_inert _ _ invalid] using before)

/-- Applying the request preserves all four substantive outcomes. A second
application of the same occurrence can never qualify as a fresh release. -/
theorem afterRelease_iff (o : Outcome) :
    m.afterRelease.Holds o ↔ m.Holds o ∧ o ≠ .voluntaryWaiver := by
  cases o with
  | withinDesert =>
    change WithinDesert m.afterRelease.assessment m.sanction ↔ WithinDesert m.assessment m.sanction ∧ _
    simp [m.afterRelease_assessment]
  | deterrence | safeReconciliation => simp [Holds, afterRelease]
  | completeRedress => simp [Holds, afterRelease, release_schedule]
  | voluntaryWaiver =>
    simp only [ne_self_iff_false, and_false, iff_false]
    intro again
    by_cases h : ScopedVoluntaryWaiver m.ledger m.request
    · exact (release_preserves_accountability _ _ h).2.1 (again.certified.outstanding rfl)
    · apply h
      simpa only [Holds, afterRelease, invalid_release_inert _ _ h] using again

end Proceeding

/-- The numerical inputs vary the sanction and the committed inspection floor.
The remaining inputs describe individual, observable facts about the same case. -/
structure TrialProfile where
  withinDesert : Bool
  deters : Bool
  safeguards : Set WaiverSafeguard
  redress : Set RedressCondition
  contact : Set ContactCondition

/-- A benchmark with both false positives and false negatives. -/
def benchmarkGame : AuditGame :=
  ⟨⟨7 / 8, by norm_num, by norm_num⟩, ⟨1 / 8, by norm_num, by norm_num⟩, 1, 1, 2,
    by norm_num, by norm_num, by norm_num⟩

/-- Lowering the inspection floor can force an excessive sanction. Reversing the
test's discrimination can make a negative sanction induce abstention. The innocent
and the nonauthor have no positive desert capacity even under the stronger floor. -/
theorem sanction_limits_at_fixed_gravity :
    let act : AssessedAct := ⟨.subject, true, 2⟩
    let high : Chance := ⟨3 / 4, by norm_num, by norm_num⟩
    let low : Chance := ⟨1 / 2, by norm_num, by norm_num⟩
    let reverse := {benchmarkGame with hitRate := benchmarkGame.falseRate, falseRate := benchmarkGame.hitRate}
    let feasible := fun (g : AuditGame) a f => ∃ s, WithinDesert a s ∧ g.Deters s f
    feasible benchmarkGame act high ∧
      ¬ feasible benchmarkGame {act with author := .other 0} high ∧
      ¬ feasible benchmarkGame {act with culpable := false} high ∧
      ¬ feasible benchmarkGame act low ∧ benchmarkGame.Deters 3 low ∧
      ¬ feasible reverse act low ∧ reverse.Deters (-3) low := by
  dsimp only
  simp only [AuditGame.capped_deterrence_iff]
  norm_num [AuditGame.deters_iff, benchmarkGame, AuditGame.exposure, AssessedAct.liability]

/-- One calibration witnesses both mixing regimes and their boundaries. The
committed high floor deters at sanction two, while discretionary inspection at
that sanction sustains an offense rate of one half. -/
theorem inspection_boundary_witnesses :
    let zero : Chance := ⟨0, by norm_num, by norm_num⟩
    let one : Chance := ⟨1, by norm_num, by norm_num⟩
    let half : Chance := ⟨1 / 2, by norm_num, by norm_num⟩
    let third : Chance := ⟨1 / 3, by norm_num, by norm_num⟩
    let twoThirds : Chance := ⟨2 / 3, by norm_num, by norm_num⟩
    let high : Chance := ⟨3 / 4, by norm_num, by norm_num⟩
    let even := {benchmarkGame with cost := 2, cost_pos := by norm_num}
    let expensive := {benchmarkGame with cost := 3, cost_pos := by norm_num}
    benchmarkGame.Deters 2 high ∧ benchmarkGame.Equilibrium 2 half twoThirds ∧
      benchmarkGame.Equilibrium 4 half third ∧ benchmarkGame.Equilibrium 1 one one ∧
      benchmarkGame.Equilibrium (4 / 3) half one ∧ benchmarkGame.Equilibrium (4 / 3) one one ∧
      even.Equilibrium 2 one zero ∧ even.Equilibrium 2 one half ∧ expensive.Equilibrium 2 one zero := by
  dsimp only
  simp only [AuditGame.deters_iff, AuditGame.Equilibrium, bestMix_iff]
  norm_num [benchmarkGame, AuditGame.exposure]

private def contactRecord (w : Wrongdoing P E) (v : Verdict P E) (profile : Set ContactCondition) :
    RelationalResponse w := by
  classical
  let marked (c : ContactCondition) := {x | x = w ∧ c ∈ profile}
  exact ⟨decide (.forgiveness ∉ profile),
    ⟨v, marked .consent, marked .changedConduct, marked .freeAffection, marked .safety,
      marked .contact, ∅, ∅, ∅⟩⟩

private theorem contactRecord_spec (w : Wrongdoing P E) (v : Verdict P E)
    (profile : Set ContactCondition) (hv : TruthfulCondemnation v w ↔ .condemnation ∈ profile) :
    ∀ c : ContactCondition, c.Holds (contactRecord w v profile) ↔ c ∈ profile := by
  classical
  intro c
  cases c with
  | condemnation => exact hv
  | _ => simp [ContactCondition.Holds, contactRecord, Forgiveness]

open scoped Classical in
/-- The injury has gravity two. The bounded sanction charges the adjudicated
liability, and the excessive sanction charges three under either verdict. -/
def trial (p : TrialProfile) (s : DeliverySchedule Bool Bool Bool Bool Bool) :
    Proceeding Bool Bool Bool Bool Bool where
  request := WaiverTrial.request
  ledger := WaiverTrial.ledger p.safeguards s
  gravity := fun _ => 2
  proposedTerms := WaiverTrial.terms p.safeguards
  sanction := if p.withinDesert then (if TruthfulCondemnation s.verdict deniedCare.wrong then 2 else 0)
    else 3
  game := benchmarkGame
  floor := if p.deters then ⟨3 / 4, by norm_num, by norm_num⟩ else ⟨1 / 4, by norm_num, by norm_num⟩
  response := contactRecord deniedCare.wrong s.verdict p.contact
  commonVerdict := rfl

/-- A profile describes the shipment on the release date, the proposed waiver,
its legal effect, and the encounter. Each safeguard is checked on that proposal. -/
structure Realizes (p : TrialProfile) (m : Proceeding P E G C R) (r : Redress P E G C R) : Prop where
  delivered : m.ledger.schedule.delivered m.request.date = [r]
  unitStock : r.quantity = 1
  desert : m.Holds .withinDesert ↔ p.withinDesert = true
  deterrence : m.Holds .deterrence ↔ p.deters = true
  safeguards : ∀ k : WaiverSafeguard, k.Holds m.ledger m.request m.proposedTerms ↔ k ∈ p.safeguards
  waiver : m.Holds .voluntaryWaiver ↔ ∀ k, k ∈ p.safeguards
  redress : ∀ k : RedressCondition, k.Holds m.ledger.schedule.verdict m.request.claim.wrong r ↔ k ∈ p.redress
  contact : ∀ k : ContactCondition, k.Holds m.response ↔ k ∈ p.contact

/-- Agreement about condemnation is necessary in every proceeding, independently
of the benchmark's particular payoffs, sanction, and signed register. -/
theorem Realizes.shared_condemnation {p : TrialProfile} {m : Proceeding P E G C R} {r}
    (h : Realizes p m r) : (.condemnsWrong ∈ p.redress ↔ .condemnation ∈ p.contact) := by
  rw [← h.redress .condemnsWrong, ← h.contact .condemnation]
  change TruthfulCondemnation _ _ ↔ TruthfulCondemnation _ _
  rw [m.commonVerdict]

/-- The proceedings alone determine the safeguard profile, including failed waivers. -/
theorem Realizes.safeguards_eq {p q : TrialProfile} {m : Proceeding P E G C R} {r t}
    (hp : Realizes p m r) (hq : Realizes q m t) : p.safeguards = q.safeguards :=
  Set.ext fun k => (hp.safeguards k).symm.trans (hq.safeguards k)

/-- The two verdict readings must agree, and a bounded deterrent requires
condemnation. Every profile satisfying both conditions occurs for the fixed injury. -/
theorem trial_profiles_iff (p : TrialProfile) :
    (∃ s r, Realizes p (trial p s) r) ↔
      (.condemnsWrong ∈ p.redress ↔ .condemnation ∈ p.contact) ∧
      (p.withinDesert = true → p.deters = true → .condemnsWrong ∈ p.redress) := by
  constructor
  · rintro ⟨s, _, h⟩
    exact ⟨h.shared_condemnation, fun bounded deters => (h.redress .condemnsWrong).1
      ((trial p s).condemnation_of_desert_and_deterrence (h.desert.2 bounded) (h.deterrence.2 deters))⟩
  · rintro ⟨agree, required⟩
    obtain ⟨s, r, sent, units, hr⟩ := redress_profiles_realizable p.redress
    have verdict : TruthfulCondemnation s.verdict deniedCare.wrong ↔ .condemnsWrong ∈ p.redress :=
      hr .condemnsWrong
    refine ⟨s, r, sent, units, ?_, ?_, WaiverTrial.safeguard_iff _ _, WaiverTrial.waiver_iff_all _ _, hr,
      contactRecord_spec _ _ _ ((hr .condemnsWrong).trans agree)⟩
    · cases hp : p.withinDesert <;> by_cases hv : TruthfulCondemnation s.verdict deniedCare.wrong <;>
        norm_num [Proceeding.Holds, WithinDesert, Proceeding.assessment, trial, WaiverTrial.ledger,
          WaiverTrial.request, WaiverTrial.key, AssessedAct.liability, hv, hp]
    · change benchmarkGame.Deters _ _ ↔ _
      rw [AuditGame.deters_iff]
      cases hp : p.withinDesert <;> cases hd : p.deters <;>
        by_cases hv : TruthfulCondemnation s.verdict deniedCare.wrong <;>
        norm_num [trial, benchmarkGame, AuditGame.exposure, hp, hd, hv]
      exact hv (verdict.2 (required hp hd))

/-- On a realized profile the actual delivery and the actual encounter determine
the corresponding outcomes, including a failed case with positive physical stock. -/
theorem Realizes.outcomes {p : TrialProfile} {m : Proceeding P E G C R} {r} (h : Realizes p m r) :
    (m.Holds .completeRedress ↔ ∀ k, k ∈ p.redress) ∧
    (m.Holds .safeReconciliation ↔ ∀ k, k ∈ p.contact) := by
  constructor
  · change (∃ a ∈ _, EffectiveRedress _ _ a) ↔ _
    rw [h.delivered]
    simp only [List.mem_singleton, exists_eq_left]
    exact forall_congr' h.redress
  · exact (reconciliation_before_and_after_forgiveness m.response).1.trans (forall_congr' h.contact)

private theorem all_except {ι : Type*} (i : ι) (p : Prop) : (∀ j, j ≠ i ∨ p) ↔ p :=
  ⟨fun h => (h i).resolve_left (not_not_intro rfl), fun h _ => Or.inr h⟩

/-- All thirty-two combinations occur for the same injury and game, with an
actual delivery, a truthful verdict, actual contact, and a surviving alternative.
Failed repair can be unusable, a failed waiver coerced, or actual contact unsafe. -/
theorem all_outcome_profiles (wanted : Set Outcome) :
    ∃ (m : Proceeding Bool Bool Bool Bool Bool), ∃ r,
      m.request = WaiverTrial.request ∧ m.assessment = ⟨.subject, true, 2⟩ ∧ m.game = benchmarkGame ∧
      m.ledger.schedule.delivered m.request.date = [r] ∧ r.quantity = 1 ∧
      TruthfulCondemnation m.ledger.schedule.verdict m.request.claim.wrong.wrong ∧
      m.request.claim.wrong.wrong ∈ m.response.evidence.actualContact ∧
      m.request.alternative ∈ m.ledger.accounts.owed ∧
      m.request.alternative ∈ m.ledger.accessible m.request.date ∧
      ∀ o, m.Holds o ↔ o ∈ wanted := by
  classical
  let p : TrialProfile := {
    withinDesert := decide (.withinDesert ∈ wanted)
    deters := decide (.deterrence ∈ wanted)
    safeguards := {k | k ≠ .unthreatened ∨ .voluntaryWaiver ∈ wanted}
    redress := {k | k ≠ .receivable ∨ .completeRedress ∈ wanted}
    contact := {k | k ≠ .safety ∨ .safeReconciliation ∈ wanted} }
  have verdict : .condemnsWrong ∈ p.redress := Or.inl (by decide)
  have condemn : .condemnation ∈ p.contact := Or.inl (by decide)
  obtain ⟨s, r, h⟩ := (trial_profiles_iff p).2 ⟨⟨fun _ => condemn, fun _ => verdict⟩, fun _ _ => verdict⟩
  have convicted : TruthfulCondemnation s.verdict deniedCare.wrong := (h.redress _).2 verdict
  refine ⟨trial p s, r, rfl, ?_, rfl, h.delivered, h.unitStock, convicted,
    (h.contact .contact).2 (Or.inl (by decide)), ?_, ⟨rfl, Or.inl (by decide)⟩, ?_⟩
  · simp [Proceeding.assessment, trial, WaiverTrial.ledger, WaiverTrial.request, WaiverTrial.key, convicted]
  · exact (WaiverTrial.owed_at p.safeguards).2.mpr (Or.inl (by decide))
  · intro o
    cases o with
    | withinDesert => simpa [p] using h.desert
    | deterrence => simpa [p] using h.deterrence
    | voluntaryWaiver => exact h.waiver.trans (all_except _ _)
    | completeRedress => exact h.outcomes.1.trans (all_except _ _)
    | safeReconciliation => exact h.outcomes.2.trans (all_except _ _)

end

end DDF.Extensions.ProportionalJusticeAndRestorativeGame
