/- Discipline: Systems Theology | Elijah Faviel -/
import DDF.UnifiedReality.QuantumAndRelativity.CausalAccess
import DDF.Physics.QuantumDecoherenceAndMeasurement
import DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
import Lean.Util.CollectAxioms

/-!
# Which Records Matter to a Reversal Experiment?

A controlled basis copy entangles a qubit with a probe. Auxiliary records
may identify the same observer in both alternatives, distinguish outcomes,
or store a distinction in joint phase alone. The spacetime test is an ideal
laboratory protocol. A bit register can be brought under coherent control
at a later event exactly when its site can send to that event. Control of
the qubit and primary probe is held fixed. No claim about minds as physical
registers, human reversibility, or a particular collapse mechanism is used.

## For Mathematical & Formal-Methods Researchers
This module formalizes coherent-vs-dephased qubit-probe entanglement
(`coherent`, `dephased`, `reversal_distinguishes`, `same_records`), auxiliary
tagging states (`tagState`, `unchanged_tag`), and relativistic spacetime
causality conditions for coherent record recovery (`Recoverable`,
`read_cone_iff`, `read_without_recovery_iff`, `two_sites_deadline`,
`near_detector_gap`). Key mathematical invariants: (1) an auxiliary record that
identifies the same observer identically across both branches (`unchanged_tag`)
factors out and does not disrupt coherent reversal, whereas a branch-distinguishing
record (or even a pure relative-phase record) decoheres the primary return
probability; (2) in Minkowski spacetime, a distributed bit register can be
coherently reversed at a target event if and only if its spacetime site lies in
the causal past of that event (`read_cone_iff`), while an observer can read a
record without being able to coherently recover it across two separated sites
once the reversal deadline passes (`two_sites_deadline`).

## For Systems Theologians & Biblical Scholars
Within **systems theology**, this module
separates carefully what quantum decoherence and relativistic causal cones do
and do not imply about personal identity and historical permanence. Holding an
observer's personal identity invariant across alternatives does not erase
quantum coherence; what irreversibly registers an event into public history is
an outcome-distinguishing record spreading across causal light cones. Once
distributed across spacelike-separated witnesses past the causal recovery
deadline, history becomes physically irreversible to local finite control
without making any reductive physicalist claim that human persons are merely
qubit registers.

### Scriptural Resonances
> Note: Scriptural references below identify structural and theological resonances
> with the formal invariants proved in this module; Lean verifies mathematical
> consequences of explicit axioms and does not derive biblical exegesis from ZFC.

- **Malachi 3:16** (*"a book of remembrance was written before him"*): Resonates
  with the sharp physical distinction between reversible local phase and
  outcome-distinguishing records that leave an irreversible causal trace across
  spacetime (`read_without_recovery_iff`, `two_sites_deadline`).
- **Matthew 10:26** (*"nothing is covered that will not be revealed"*): Resonates
  with the relativistic causal-cone characterization (`read_cone_iff`) showing how
  records propagate irreversibly into future light cones beyond local erasure.
- **1 Corinthians 15:35-44** (*"God gives it a body as he has chosen, and to
  each kind of seed its own body"*): Resonates with `unchanged_tag` and the
  explicit methodological boundary separating personal bearer continuity from
  any reductive identification of minds with fragile physical registers.
-/

namespace DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords

noncomputable section
open DDF.Physics.QuantumDecoherenceAndMeasurement
open Matrix
open scoped Matrix ComplexOrder
open DDF.UnifiedReality.QuantumAndRelativity.ThreePlusOneRelativityAndHorizons
open DDF.UnifiedReality.QuantumAndRelativity.CausalAccess

section Records

/-- Start with the plus state and copy its computational basis into the probe. -/
def coherent := coupled (qubitState false).matrix

/-- The ensemble after an ideal complete nonselective computational-basis
projection of the same joint record. -/
def dephased := coupled mixedQubit

theorem plus_diag (b : Bool) : (qubitState false).matrix b b = 1 / 2 := by
  have h := congrArg (fun m : Operator Bool => m b b)
    ((reduced_coupled (qubitState false).matrix).symm.trans
      (by rw [coupled_qubit, reduced_bell]))
  simpa [mixedQubit] using h

theorem dephased_is_diagonal (i j : Bool × Bool) :
    dephased i j = if i = j then coherent i i else 0 := by
  rcases i with ⟨a,b⟩
  rcases j with ⟨c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;>
    simp [dephased, coherent, coupled_apply, mixedQubit, diagonal, plus_diag]

theorem same_records :
    (∀ a b : Bool, coherent (a,b) (a,b) = if a = b then 1/2 else 0) ∧
    (∀ i, coherent i i = dephased i i) ∧
    partialTrace coherent = partialTrace dephased ∧
    probeMarginal coherent = probeMarginal dephased := by
  refine ⟨?_,fun i => by simp [dephased_is_diagonal],?_,?_⟩
  · intro a b
    simp [coherent,coupled_apply,plus_diag]
  · rw [coherent, coupled_qubit, reduced_bell, dephased, reduced_coupled]
    ext i j
    cases i <;> cases j <;> simp [mixedQubit,diagonal]
  · rw [coherent,coupled_qubit,probeMarginal_bell]
    ext i j
    cases i <;> cases j <;>
      simp [probeMarginal,dephased,partialTrace_apply,submatrix_apply,coupled_apply,mixedQubit,diagonal]

/-- Undo the coupling coherently and test for the initial plus state. -/
def plusReturn (joint : Operator (Bool × Bool)) : ℂ :=
  ((qubitState false).matrix * partialTrace (evolve (copyGate.permMatrix ℂ)ᴴ joint)).trace

theorem reversal_distinguishes : plusReturn coherent = 1 ∧ plusReturn dephased = 1/2 := by
  have back (m : Operator Bool) :
      plusReturn (coupled m) = ((qubitState false).matrix * m).trace := by
    rw [plusReturn,coupled,undo_evolution copyGate_unitary,partialTrace_ready]
  have mix : mixedQubit = (1/2 : ℂ) • (1 : Operator Bool) := by
    ext i j
    cases i <;> cases j <;> simp [mixedQubit,diagonal]
  constructor
  · rw [coherent,back,← pow_two]
    exact projector_purity (qubitKet_normalized false)
  · rw [dephased,back,mix,Matrix.mul_smul, Matrix.mul_one, Matrix.trace_smul,
      (qubitState false).trace_one, smul_eq_mul, mul_one]

/-- Either definite computational outcome gives the same return probability,
independently of which outcome was selected in that run. -/
theorem each_definite_record (b : Bool) :
    plusReturn (coupled (diagonal (fun i => if i = b then (1 : ℂ) else 0))) = 1/2 := by
  rw [plusReturn,coupled,undo_evolution copyGate_unitary,partialTrace_ready]
  cases b <;> simp [Matrix.trace, Matrix.mul_diagonal, plus_diag]

/-- A fixed personal identifier does not allow a function of the local
probe state to tell these two preparations apart. -/
theorem local_limit {I R : Type*} (key : I) (readout : I → Operator Bool → R) :
    readout key (probeMarginal coherent) = readout key (probeMarginal dephased) :=
  congrArg (readout key) same_records.2.2.2

/-- For an observer unchanged by interchanging two outcome names, a fair
probability table and identity alone supply no deterministic label-neutral
selection rule. This does not rule out a stochastic law or additional data. -/
theorem no_symmetric_choice {I : Type*} (key : I) :
    ¬ ∃ choose : I → (Bool → ℝ) → Bool, ∀ w : Bool → ℝ,
      choose key (fun b => w (!b)) = !(choose key w) := by
  rintro ⟨choose,h⟩
  have e := h (fun _ => (1/2 : ℝ))
  change choose key (fun _ => (1/2 : ℝ)) = !(choose key (fun _ => (1/2 : ℝ))) at e
  cases he : choose key (fun _ => (1/2 : ℝ)) <;> rw [he] at e <;> contradiction

end Records


section IdentityRecord

variable {E : Type*} [Fintype E]

/-- Conditional records are normalized vectors of a hypothetical auxiliary
quantum system E. This section makes no claim that persons are vectors. -/
def tagState (t : Bool → E → ℂ) : Operator Bool :=
  partialTrace (projector (fun z : Bool × E => qubitKet false z.1 * t z.1 z.2))

/-- The same tag on both alternatives preserves the full initial state.
The tag could be perfectly distinctive among different observers. -/
theorem unchanged_tag (key : E → ℂ) (norm : key ⬝ᵥ star key = 1) :
    tagState (fun _ => key) = (qubitState false).matrix := by
  ext i j
  unfold tagState
  refine (partialTrace_tagged (qubitKet false) (fun _ => key) i j).trans ?_
  change qubitKet false i * star (qubitKet false j) * (key ⬝ᵥ star key) =
    qubitKet false i * star (qubitKet false j)
  rw [norm,mul_one]

/-- Conditional record overlap determines how much coherence remains. -/
theorem tag_coherence (t : Bool → E → ℂ) :
    tagState t false true = 1/2 * (t false ⬝ᵥ star (t true)) := by
  unfold tagState
  rw [partialTrace_tagged]
  have h : qubitKet false false * star (qubitKet false true) = 1/2 := initial_coherence
  rw [h]

/-- Full loss of the off-diagonal term is equivalent to orthogonal tags
for this input. Reduced-state dephasing alone never specifies a selected bit. -/
theorem zero_coherence_iff_orthogonal (t : Bool → E → ℂ) :
    tagState t false true = 0 ↔ t false ⬝ᵥ star (t true) = 0 := by
  rw [tag_coherence, mul_eq_zero]
  norm_num


/-- For a perfect auxiliary record even ideal control of the qubit and
primary probe cannot distinguish the remaining state from a collapse
mixture. In this case the return test gives one half without a collapse. -/
theorem remaining_record (t : Bool → E → ℂ) (normalized : ∀ b, t b ⬝ᵥ star (t b) = 1)
    (orth : t false ⬝ᵥ star (t true) = 0) :
    tagState t = mixedQubit ∧ coupled (tagState t) = dephased ∧
      plusReturn (coupled (tagState t)) = 1/2 := by
  have eq : tagState t = mixedQubit := by
    ext i j
    by_cases h : i = j
    · subst j
      unfold tagState
      rw [partialTrace_tagged, normalized, mul_one, mixedQubit, diagonal_apply_eq]
      exact plus_diag i
    · have rev : t true ⬝ᵥ star (t false) = 0 := by
        simpa [dotProduct, mul_comm] using congrArg star orth
      cases i <;> cases j
      · exact (h rfl).elim
      · rw [(zero_coherence_iff_orthogonal t).mpr orth]
        simp [mixedQubit]
      · unfold tagState
        rw [partialTrace_tagged, rev, mul_zero]
        simp [mixedQubit]
      · exact (h rfl).elim
  exact ⟨eq, by rw [eq]; rfl, by rw [eq]; exact reversal_distinguishes.2⟩

/-- A distinction can live entirely in the *relationship* between records.
Both individual reduced states coincide. Together the two states are
orthogonal, so leaving both behind is enough to destroy local interference. -/
theorem distributed_record :
    (∀ b, partialTrace (projector (bellKet b)) = mixedQubit ∧
      probeMarginal (projector (bellKet b)) = mixedQubit) ∧
    bellKet false ⬝ᵥ star (bellKet true) = 0 ∧
    tagState bellKet = mixedQubit ∧ plusReturn (coupled (tagState bellKet)) = 1/2 := by
  have h : bellKet false ⬝ᵥ star (bellKet true) = 0 := by
    simp [dotProduct, Fintype.sum_prod_type, bellKet, qubitKet]
  obtain ⟨eq, _, back⟩ := remaining_record bellKet bell_normalized h
  exact ⟨fun b => ⟨reduced_bell b, probeMarginal_bell b⟩, h, eq, back⟩

end IdentityRecord

section Visibility

/-- A pair of normalized real-amplitude environment tags with tunable
overlap r. These are auxiliary records, not a model of a human being. -/
def environment (r : ℝ) (b i : Bool) : ℂ :=
  if b then (if i then (Real.sqrt (1-r^2) : ℂ) else (r : ℂ))
  else (if i then 0 else 1)

theorem environment_overlap {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (a b : Bool) :
    environment r a ⬝ᵥ star (environment r b) = if a = b then 1 else (r : ℂ) := by
  have hs : (Real.sqrt (1-r^2) : ℂ) ^ 2 = (1:ℂ) - (r:ℂ)^2 := by
    exact_mod_cast Real.sq_sqrt (show 0 ≤ 1-r^2 by nlinarith [hr.1, hr.2])
  cases a <;> cases b <;> simp [dotProduct, environment]
  linear_combination hs

/-- The survival fraction s multiplies the coherent preparation. The
remaining fraction underwent a complete nonselective projection.
The physical-contraction interval `s ∈ [0, 1]` with `r ∈ [0, 1]` is a
sufficient guard ensuring `observed s r` is a valid density operator (packaged
as a `Density Bool` by `observedDensity` and certified in `observed_return`);
for `r ∈ [0, 1]`, the exact matrix positivity criterion is `|s * r| ≤ 1`
(proved in `observed_posSemidef_iff`). -/
def observed (s r : ℝ) : Operator Bool :=
  (s : ℂ) • tagState (environment r) + ((1:ℂ) - s) • mixedQubit

theorem plus_entry (a b : Bool) : (qubitState false).matrix a b = 1/2 := by
  change qubitKet false a * star (qubitKet false b) = _
  have h : qubitKet false false * star (qubitKet false true) = 1/2 := initial_coherence
  simpa [qubitKet] using h

theorem minus_entry (a b : Bool) :
    (qubitState true).matrix a b = if a = b then 1/2 else -(1/2 : ℂ) := by
  change qubitKet true a * star (qubitKet true b) = _
  have h : qubitKet false false * star (qubitKet false true) = 1/2 := initial_coherence
  cases a <;> cases b <;> simpa [qubitKet] using h

/-- All entries depend on the two mechanisms through their product. -/
theorem observed_cell (s : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) (a b : Bool) :
    observed s r a b = if a = b then 1/2 else ((s*r : ℝ) : ℂ) / 2 := by
  have h : qubitKet false a * star (qubitKet false b) = 1/2 := plus_entry _ _
  change (s : ℂ) * tagState (environment r) a b +
    (1 - (s : ℂ)) * mixedQubit a b = _
  rw [tagState, partialTrace_tagged, environment_overlap hr, h, mixedQubit, diagonal_apply,
    Complex.ofReal_mul]
  split <;> ring

theorem observed_eq_iff {s t r u : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1)
    (hu : u ∈ Set.Icc (0 : ℝ) 1) :
    observed s r = observed t u ↔ s*r = t*u := by
  constructor
  · intro eq
    have h := congrArg (fun m : Operator Bool => m false true) eq
    simp [observed_cell _ hr, observed_cell _ hu] at h
    exact_mod_cast h
  · intro h
    ext a b
    rw [observed_cell s hr, observed_cell t hu, h]

/-- Spectral decomposition of `observed s r` in the `|+⟩, |-⟩` eigenbasis. -/
theorem observed_spectral_decomp (s : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    observed s r =
      ((1 + s * r) / 2 : ℝ) • (qubitState false).matrix +
      ((1 - s * r) / 2 : ℝ) • (qubitState true).matrix := by
  ext a b
  rw [observed_cell s hr]
  simp only [Matrix.add_apply, Matrix.smul_apply, Complex.real_smul, plus_entry, minus_entry]
  push_cast
  split <;> ring

/-- For physical survival fractions `s ∈ [0, 1]` and overlaps `r ∈ [0, 1]`,
`observed s r` is a valid positive semidefinite unit-trace density operator. -/
def observedDensity {s r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1) (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    Density Bool where
  matrix := observed s r
  positive := by
    rw [observed_spectral_decomp s hr]
    have h1 : (0 : ℝ) ≤ (1 + s * r) / 2 := by nlinarith [hs.1, hr.1]
    have h2 : (0 : ℝ) ≤ (1 - s * r) / 2 := by nlinarith [hs.1, hs.2, hr.1, hr.2]
    exact ((qubitState false).positive.smul h1).add ((qubitState true).positive.smul h2)
  trace_one := by
    simp [Matrix.trace, Matrix.diag, observed_cell s hr]

/-- Exact positive-semidefiniteness characterization for `observed s r` when
`r ∈ [0, 1]`: `(observed s r).PosSemidef ↔ |s * r| ≤ 1`. Thus `s ∈ [0, 1]` is a
sufficient physical-contraction guard for `0 ≤ r ≤ 1`, not a necessary condition
for matrix positivity: for instance `observed 2 (1 / 2) = observed 1 1` is
positive semidefinite (`|2 * (1 / 2)| = 1 ≤ 1`), whereas `observed 2 1` fails
positivity (`|2 * 1| = 2 > 1`). -/
theorem observed_posSemidef_iff (s : ℝ) {r : ℝ} (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    (observed s r).PosSemidef ↔ |s * r| ≤ 1 := by
  constructor
  · intro hpos
    have hplus : (0 : ℝ) ≤ 1 + s * r := by
      let v : Bool → ℂ := fun _ => (1 : ℂ)
      have hvec : 0 ≤ star v ⬝ᵥ (observed s r *ᵥ v) := hpos.dotProduct_mulVec_nonneg v
      have hval : star v ⬝ᵥ (observed s r *ᵥ v) = ((1 + s * r : ℝ) : ℂ) := by
        simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply,
          star_one, observed_cell s hr]
        push_cast
        ring
      rw [hval] at hvec
      exact_mod_cast (Complex.nonneg_iff.mp hvec).1
    have hminus : (0 : ℝ) ≤ 1 - s * r := by
      let v : Bool → ℂ := fun b => if b then (-1 : ℂ) else 1
      have hvec : 0 ≤ star v ⬝ᵥ (observed s r *ᵥ v) := hpos.dotProduct_mulVec_nonneg v
      have hval : star v ⬝ᵥ (observed s r *ᵥ v) = ((1 - s * r : ℝ) : ℂ) := by
        simp [v, dotProduct, Matrix.mulVec, observed_cell s hr]
        ring
      rw [hval] at hvec
      exact_mod_cast (Complex.nonneg_iff.mp hvec).1
    exact abs_le.mpr ⟨by linarith, by linarith⟩
  · intro habs
    rw [observed_spectral_decomp s hr]
    have ⟨hlo, hhi⟩ := abs_le.mp habs
    have h1 : (0 : ℝ) ≤ (1 + s * r) / 2 := by linarith
    have h2 : (0 : ℝ) ≤ (1 - s * r) / 2 := by linarith
    exact ((qubitState false).positive.smul h1).add ((qubitState true).positive.smul h2)

/-- Concrete witness that `s ∈ [0, 1]` is sufficient rather than necessary for
matrix positivity when `r ∈ [0, 1]`: `observed 2 (1 / 2) = observed 1 1` is
positive semidefinite and unit-trace even though `s = 2 ∉ [0, 1]`. -/
theorem observed_two_half_posSemidef :
    observed 2 (1 / 2) = observed 1 1 ∧
    (observed 2 (1 / 2)).PosSemidef ∧
    (observed 2 (1 / 2)).trace = 1 := by
  have hr : (1 / 2 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num [Set.mem_Icc]
  have h1 : (1 : ℝ) ∈ Set.Icc (0 : ℝ) 1 := by norm_num [Set.mem_Icc]
  have heq : observed 2 (1 / 2) = observed 1 1 := (observed_eq_iff hr h1).mpr (by norm_num)
  refine ⟨heq, (observed_posSemidef_iff 2 hr).mpr (by norm_num),
    heq ▸ (observedDensity h1 h1).trace_one⟩

/-- The physical-contraction guard `s ∈ [0, 1]` is sufficient (not necessary)
for positivity when `0 ≤ r ≤ 1`; when `|s * r| > 1`, `observed s r` fails
positivity: in particular `observed 2 1` is not positive semidefinite (and its
formal `plusReturn` value `3 / 2` is not a probability). -/
theorem observed_two_one_not_posSemidef : ¬ (observed 2 1).PosSemidef := by
  intro hpos
  let v : Bool → ℂ := fun b => if b then (-1 : ℂ) else 1
  have hvec : 0 ≤ star v ⬝ᵥ (observed 2 1 *ᵥ v) := hpos.dotProduct_mulVec_nonneg v
  have hval : star v ⬝ᵥ (observed 2 1 *ᵥ v) = (-1 : ℂ) := by
    simp only [v, dotProduct, Matrix.mulVec, Fintype.sum_bool, Pi.star_apply,
      observed_cell 2 (by norm_num [Set.mem_Icc] : (1 : ℝ) ∈ Set.Icc 0 1)]
    norm_num
  rw [hval] at hvec
  have hre : (0 : ℝ) ≤ ((-1 : ℂ)).re := (Complex.nonneg_iff.mp hvec).1
  norm_num at hre

/-- Physical visibility law: for valid survival fraction `s ∈ [0, 1]` and
environment overlap `r ∈ [0, 1]`, `observed s r` is a valid positive semidefinite
unit-trace state whose return probability equals `(1 + s * r) / 2 ∈ [0, 1]`. -/
theorem observed_return (s : ℝ) {r : ℝ} (hs : s ∈ Set.Icc (0 : ℝ) 1)
    (hr : r ∈ Set.Icc (0 : ℝ) 1) :
    plusReturn (coupled (observed s r)) = (1 + ((s*r : ℝ) : ℂ)) / 2 ∧
    (observed s r).PosSemidef ∧
    (observed s r).trace = 1 ∧
    (1 + s * r) / 2 ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨?_, (observedDensity hs hr).positive, (observedDensity hs hr).trace_one, ?_⟩
  · rw [plusReturn, coupled, undo_evolution copyGate_unitary, partialTrace_ready]
    simp only [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_bool, plus_entry,
      observed_cell s hr]
    norm_num
    ring
  · constructor <;> nlinarith [hs.1, hs.2, hr.1, hr.2]

/-- Sharp partial identification. If visibility v is measured, every
collapse fraction from zero through 1-v is consistent with the entire
reduced matrix in this family, including the endpoints. -/
theorem collapse_interval {v p : ℝ} (hv : v ∈ Set.Icc (0 : ℝ) 1) :
    (p ∈ Set.Icc (0 : ℝ) 1 ∧ ∃ r ∈ Set.Icc (0 : ℝ) 1,
      observed (1-p) r = observed 1 v) ↔ p ∈ Set.Icc (0 : ℝ) (1-v) := by
  constructor
  · rintro ⟨hp, r, hr, eq⟩
    have h := (observed_eq_iff hr hv).mp eq
    exact ⟨hp.1, by nlinarith [hp.2, hr.2]⟩
  · intro hp
    have bound : p ≤ 1 := by linarith [hp.2, hv.1]
    refine ⟨⟨hp.1, bound⟩, ?_⟩
    by_cases h : p = 1
    · have v0 : v = 0 := by linarith [hp.2, hv.1]
      refine ⟨0, ⟨le_rfl, zero_le_one⟩, ?_⟩
      apply (observed_eq_iff (r := 0) ⟨le_rfl, zero_le_one⟩ hv).mpr
      simp [v0]
    · have pos : 0 < 1-p := by linarith [lt_of_le_of_ne bound h]
      have hr : v / (1-p) ∈ Set.Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hv.1 pos.le, (div_le_iff₀ pos).mpr (by linarith [hp.2])⟩
      exact ⟨_, hr, (observed_eq_iff hr hv).mpr (by rw [mul_div_cancel₀ _ pos.ne', one_mul])⟩

end Visibility

section FiniteRegisters

variable {I : Type*}

/-- Each register stores a bit conditional on the branch. A control mask
specifies the registers reversibly uncomputed at the collection site. -/
def clear (bits : Bool → I → Bool) (mask : I → Bool) (b : Bool) (x : I → Bool) : I → Bool :=
  fun i => if mask i then x i ^^ bits b i else x i

theorem clear_twice (bits : Bool → I → Bool) (mask : I → Bool) (b : Bool) (x : I → Bool) :
    clear bits mask b (clear bits mask b x) = x := by
  funext i
  simp only [clear]
  cases mask i <;> simp

/-- The controlled operation is an involutive basis permutation. -/
def control (bits : Bool → I → Bool) (mask : I → Bool) : Equiv.Perm (Bool × (I → Bool)) where
  toFun z := (z.1, clear bits mask z.1 z.2)
  invFun z := (z.1, clear bits mask z.1 z.2)
  left_inv z := by simp [clear_twice]
  right_inv z := by simp [clear_twice]

variable [Fintype I] [DecidableEq I]

theorem control_unitary (bits : Bool → I → Bool) (mask : I → Bool) :
    IsUnitary ((control bits mask).permMatrix ℂ) := by
  rw [IsUnitary, conjTranspose_permMatrix, ← permMatrix_mul, mul_inv_cancel, permMatrix_one]

def basisFlag (x : I → Bool) : (I → Bool) → ℂ := fun y => if y = x then 1 else 0

theorem basis_overlap (x y : I → Bool) :
    basisFlag x ⬝ᵥ star (basisFlag y) = if x = y then 1 else 0 := by
  simp [basisFlag, dotProduct, eq_comm]

def residual (bits : Bool → I → Bool) (mask : I → Bool) (b : Bool) :=
  clear bits mask b (bits b)

def afterControl (bits : Bool → I → Bool) (mask : I → Bool) : Operator Bool :=
  tagState (fun b => basisFlag (residual bits mask b))

omit [DecidableEq I] in
/-- Pulling back the input amplitudes along the inverse permutation
gives exactly the residual ket used in the partial trace. -/
theorem control_on_ket (bits : Bool → I → Bool) (mask : I → Bool)
    (z : Bool × (I → Bool)) :
    (fun w : Bool × (I → Bool) => qubitKet false w.1 * basisFlag (bits w.1) w.2)
      ((control bits mask).symm z) =
    qubitKet false z.1 * basisFlag (residual bits mask z.1) z.2 := by
  have equiv : clear bits mask z.1 z.2 = bits z.1 ↔ z.2 = residual bits mask z.1 := by
    constructor
    · intro h
      rw [residual, ← h, clear_twice]
    · intro h
      rw [h, residual, clear_twice]
  change qubitKet false z.1 * basisFlag (bits z.1) (clear bits mask z.1 z.2) = _
  simp only [basisFlag, equiv]

/-- A full two-case recovery law. A common identifier is harmless even
if it is beyond reach. One uncollected distinguishing bit is sufficient. -/
theorem recovery_split (bits : Bool → I → Bool) (mask : I → Bool) :
    ((∀ i, bits false i ≠ bits true i → mask i = true) ∧
      afterControl bits mask = (qubitState false).matrix ∧
      plusReturn (coupled (afterControl bits mask)) = 1) ∨
    ((∃ i, bits false i ≠ bits true i ∧ mask i = false) ∧
      afterControl bits mask = mixedQubit ∧
      plusReturn (coupled (afterControl bits mask)) = 1/2) := by
  by_cases h : ∀ i, bits false i ≠ bits true i → mask i = true
  · have same (b : Bool) : residual bits mask b = residual bits mask false := by
      funext i
      by_cases eq : bits false i = bits true i
      · cases b <;> simp [residual, clear, eq]
      · simp [residual, clear, h i eq]
    have eq : afterControl bits mask = (qubitState false).matrix := by
      unfold afterControl
      rw [show (fun b => basisFlag (residual bits mask b)) =
          (fun _ => basisFlag (residual bits mask false)) from
        funext fun b => congrArg basisFlag (same b)]
      exact unchanged_tag _ (by simp [basis_overlap])
    exact .inl ⟨h, eq, by rw [eq]; exact reversal_distinguishes.1⟩
  · push Not at h
    obtain ⟨i, diff, off⟩ := h
    have off' : mask i = false := by simpa using off
    have ne : residual bits mask false ≠ residual bits mask true := by
      intro eq
      exact diff (by simpa [residual, clear, off'] using congrFun eq i)
    obtain ⟨eq, _, back⟩ := remaining_record (fun b => basisFlag (residual bits mask b))
      (fun _ => by simp [basis_overlap]) (by simp [basis_overlap, ne])
    exact .inr ⟨⟨i, diff, off'⟩, eq, back⟩

/-- One independent reversible return path per controlled register.
The idealization allows parallel paths with unlimited capacity. -/
def Collectable (site : I → Event31) (e : Event31) (mask : I → Bool) : Prop :=
  ∀ i, mask i = true → ∃ P : Plan31, (∀ f, SequentialIn31 f P) ∧ Influences31 P (site i) e

/-- Necessary and sufficient geometry for this protocol, using the
operational relay theorem on the same spacetime as the spin detectors. -/
theorem recovery_cone_iff (bits : Bool → I → Bool) (site : I → Event31) (e : Event31) :
    (∃ mask, Collectable site e mask ∧ plusReturn (coupled (afterControl bits mask)) = 1) ↔
      ∀ i, bits false i ≠ bits true i → CausalFuture31 (site i) e := by
  classical
  constructor
  · rintro ⟨mask, ok, back⟩ i diff
    rcases recovery_split bits mask with ⟨all, _⟩ | ⟨_, _, half⟩
    · exact (possible_relay_iff _ _).mp (ok i (all i diff))
    · rw [back] at half
      norm_num at half
  · intro all
    let mask := fun i => decide (bits false i ≠ bits true i)
    refine ⟨mask, fun i h => (possible_relay_iff _ _).mpr (all i (of_decide_eq_true h)), ?_⟩
    rcases recovery_split bits mask with ⟨_, _, back⟩ | ⟨⟨i, diff, off⟩, _⟩
    · exact back
    · simp [mask, diff] at off

/-- Which-path readout with ideal access at e. The readout and coherent
uncomputation are alternative experiments on the same preparation. -/
def viewAt (bits : Bool → I → Bool) (site : I → Event31) (e : Event31)
    (b : Bool) (i : I) : Option Bool := by
  classical
  exact if CausalFuture31 (site i) e then some (bits b i) else none

def Readable (bits : Bool → I → Bool) (site : I → Event31) (e : Event31) : Prop :=
  ∃ decode : (I → Option Bool) → Bool, ∀ b, decode (viewAt bits site e b) = b

def Recoverable (bits : Bool → I → Bool) (site : I → Event31) (e : Event31) : Prop :=
  ∃ mask, Collectable site e mask ∧ plusReturn (coupled (afterControl bits mask)) = 1

omit [Fintype I] [DecidableEq I] in
theorem read_cone_iff (bits : Bool → I → Bool) (site : I → Event31) (e : Event31) :
    Readable bits site e ↔
      ∃ i, bits false i ≠ bits true i ∧ CausalFuture31 (site i) e := by
  classical
  constructor
  · rintro ⟨decode, ok⟩
    by_contra none
    have eq : viewAt bits site e false = viewAt bits site e true := by
      funext i
      by_cases h : CausalFuture31 (site i) e
      · have same : bits false i = bits true i := by
          by_contra diff
          exact none ⟨i, diff, h⟩
        simp [viewAt, h, same]
      · simp [viewAt, h]
    exact Bool.false_ne_true ((ok false).symm.trans ((congrArg decode eq).trans (ok true)))
  · rintro ⟨i, diff, hit⟩
    refine ⟨fun w => decide (w i = some (bits true i)), ?_⟩
    intro b
    cases b <;> simp [viewAt, hit, diff]

/-- The gap between learning and recovering is exactly a split of
distinguishing registers across the collection event's causal horizon. -/
theorem read_without_recovery_iff (bits : Bool → I → Bool) (site : I → Event31) (e : Event31) :
    Readable bits site e ∧ ¬ Recoverable bits site e ↔
      (∃ i, bits false i ≠ bits true i ∧ CausalFuture31 (site i) e) ∧
      (∃ j, bits false j ≠ bits true j ∧ ¬ CausalFuture31 (site j) e) := by
  rw [read_cone_iff, Recoverable, recovery_cone_iff]
  push Not
  rfl

end FiniteRegisters

open DDF.UnifiedReality.CrossLayerSpine.OntologyToPhysics
open DDF.Physics.SpacetimeCausalityAndRelativity (causalFuture_space)

def detector (i : Bool) : Event31 :=
  if i then singletExperiment.right else singletExperiment.left

/-- Both detectors record the same branch bit. At the source location,
copies made at time one can first be jointly uncomputed at time two. -/
theorem two_sites_deadline (t : ℝ) :
    (∃ mask, Collectable detector (t, 0) mask ∧
      plusReturn (coupled (afterControl (fun b _ => b) mask)) = 1) ↔ 2 ≤ t := by
  rw [recovery_cone_iff]
  constructor
  · intro h
    have edge := h false Bool.false_ne_true
    norm_num [detector, singletExperiment, CausalFuture31, causalFuture_space] at edge
    rw [abs_of_nonneg (by linarith [edge.1] : 0 ≤ t-1)] at edge
    linarith
  · intro h i _
    cases i <;> norm_num [detector, singletExperiment, CausalFuture31, causalFuture_space] <;>
      rw [abs_of_nonneg (by linarith : 0 ≤ t-1)] <;> constructor <;> linarith

/-- Half a time unit after the left copy, the left lab can read the
outcome but cannot recover the superposition by the specified protocol. -/
theorem near_detector_gap :
    let e : Event31 := (3/2, singletExperiment.left.2)
    let bits := fun (b : Bool) (_ : Bool) => b
    Readable bits detector e ∧ ¬ Recoverable bits detector e := by
  dsimp only
  apply (read_without_recovery_iff _ _ _).mpr
  exact ⟨⟨false, Bool.false_ne_true, by
    norm_num [detector, singletExperiment, CausalFuture31, causalFuture_space]⟩,
    ⟨true, Bool.false_ne_true, by
    norm_num [detector, singletExperiment, CausalFuture31, causalFuture_space]⟩⟩

end

end DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
