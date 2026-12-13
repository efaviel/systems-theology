import DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords
import DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence
import Lean.Util.CollectAxioms

/-!
# Q01. In their midst

**Question.** Where exactly is Jesus when two or three gather in his name
(Matthew 18:15-20)? Could the Holy Spirit establish something between two
people that neither possesses independently? Could their relationship itself
become a place where Christ is present, and could he heal that bond through
one participant without overriding the other's freedom?

**Answer.** I take Jesus to mean that he himself attends the people in
their common act of coming under his name. One can pray for another alone.
Neither one alone can pray *with* the other. The new thing can be a shared
act whose participants remain distinct and whose Lord is already there
to be addressed. The relation can be a place of encounter in that sense.
The speaker retains the first person. The group does not produce him, own a
fraction of him apiece, or gain a guarantee that its judgment is his. His
words locate the meeting with him among these people. They give no spatial
coordinates, physical substrate or minimum attendance rule for all presence.
Compare the continuing promise in Matthew 28:20.

There is an unusually concrete clue to that location. In 18:2 Jesus places
a child ἐν μέσῳ αὐτῶν. In 18:20 he says he is ἐν μέσῳ αὐτῶν. Verse 5 has
already linked receiving such a child in his name with receiving him. Read
together, the two scenes make me ask whose voice the gathered adults put
in the middle. A group invoking Jesus while silencing the least powerful
member should reckon with the possibility that he is judging its conduct.
This reading of the echo keeps the child and Christ distinct.

In verses 15-17 a brother can listen or repeatedly refuse. The witnesses
of verse 16 establish a matter. In verses 18-20 binding and loosing, an
agreed petition to the Father and Jesus' presence belong together. The
γάρ of verse 20 gives a reason for the assurance just given. The two in
prayer need not be the two parties to the wrong. Two may pray faithfully
about a third who still refuses. A narrow reading stresses ecclesial
discernment. A wider reading includes other common prayer. Neither requires
a successful reconciliation before Jesus can be present. The disputed
"against you" in verse 15 affects who initiates correction. It does not
remove the conditional response or settle whether contact is safe.

**Bridge from Scripture.** The Spirit is not named in verse 20. Ephesians
2:14-22 supplies a further premise. In its own setting Jews and Gentiles
have access to the Father in one Spirit through Christ and are built together
as God's dwelling. First Corinthians 12:12-22 gives distinct members whose
weaker members are necessary. Applying that corporate account to a little
gathering is a theological inference. Jesus' promise is my reason for saying
*who* is present. Even perfect observations of a pair would not identify
their benefactor. A more restricted reading can affirm Christ's authority
in the assembly without positing a new entity inhabiting every friendship.

**What can change through one person?** Suppose the person who kept another's
money finally returns it through an intermediary. The injured person can
truthfully say both that the money has come back and that they still decline
contact. The first sentence names a change in what one owes the other.
The second is theirs to say. In DDF's actual accounts and consent protocol,
`restitution_without_access` proves this for an adjudicated positive
balance and a completed receipt. `one_party_can_complete_iff` asks what
permission a cooperating offender can bring about while leaving the other's
record fixed. The other's free assent to this very proposal, a clear venue
and no case bar are jointly necessary and sufficient. The result concerns
permission under that screen. It presumes current authentic records and
does not establish safety beyond the screen, inward trust or reconciliation.
A promise of presence gives nobody a right to demand a private meeting.

**A separate physical test.** Could real change in a joint property ever
leave one side completely untouched? DDF's Bell pair has two orthogonal
relative signs. `joint_readout` distinguishes them with a joint projection.
Both individual density matrices together, supplied as separate descriptions,
give the same report in either case. Matched measurement outcomes can carry
correlations omitted from those descriptions. In the model the source,
the joint record, the accessible share and a report are distinct.

For pure tags, `reset_iff` gives the exact price of a common final tag.
Every inaccessible joint marginal must already equal the target marginal,
and unequal input kets must have distinct control values. The protocol uses
one reversible operation on A per available signal with exact phases across
branches. Its existence proof extends a Gram-preserving map on a subspace.
It assumes coherent control of those values, with no limit on implementation
cost. For Bell signs a source-controlled phase on A suffices for every source
amplitude. B is untouched. The DDF return probability rises from 1/2 to 1.
Neither participant can derive the required control from the local states.

Two failures sharpen the result. Even allowing a fixed local channel to
discard information, `blind_ceiling` bounds its worst-sign probability of
hitting the plus Bell state by 1/2. Local dephasing attains that value on
both inputs. With a third coherent register C, all three single-register
states can be identical across both signs, while the B,C correlation
prevents *every* common target under reversible action on A, even with the
source. `third_register_boundary` tests exactly which added phase causes
this. An experiment could toggle that coupling, compare each one-register
state and then measure the real B,C coherence between 00 and 01. It changes
from +1/4 to -1/4 on the obstructed branch. A useful extension would bound
the best imperfect recovery when this leakage is small.

These are laboratory possibilities. A person has no assigned qubit here.
An unchanged marginal cannot certify human freedom. A joint property also
has ordinary explanations, such as two people undertaking the same promise.
The physical test rules out a blanket impossibility argument. It cannot
identify the Holy Spirit, detect Christ, or confer another person's assent.

**Texts and prior mathematics.** DDF's source anchor SRC.NT.MATT.18.15-17
and dossier PHIL.PLW.005 distinguish the variant and the safety question.
The purification result is established mathematics. See Watrous, theorem
2.12, and Lo and Chau on unilateral transformations in bit commitment.

* https://ebible.org/engwebp/MAT18.htm
* https://ebible.org/engwebp/MAT28.htm
* https://biblehub.com/text/matthew/18-2.htm
* https://biblehub.com/text/matthew/18-5.htm
* https://biblehub.com/text/matthew/18-20.htm
* https://ebible.org/engwebp/EPH02.htm
* https://ebible.org/engwebp/1CO12.htm
* https://cs.uwaterloo.ca/~watrous/TQI/TQI.2.pdf
* https://arxiv.org/pdf/quant-ph/9603004
-/

namespace DDF.Explorations.Q01

open Matrix
open scoped Matrix
open DDF.Physics.QuantumDecoherenceAndMeasurement
open DDF.Physics.QuantumCore (IsUnitary)
open DDF.UnifiedReality.QuantumAndRelativity.QuantumPersonalRecords

noncomputable section

section Repair

variable {A B X D : Type*} [Fintype A]

/-- B indexes every degree of freedom that is left alone. Holding its basis
index fixed gives an amplitude vector in the accessible register A. -/
def slice (t : B × A → ℂ) (i : B) : EuclideanSpace ℂ A :=
  WithLp.toLp 2 (fun j => t (i, j))

def outside (t : B × A → ℂ) : Operator B := partialTrace (projector t)

theorem outside_entry (t : B × A → ℂ) (i j : B) :
    outside t i j = inner ℂ (slice t j) (slice t i) := by
  rw [outside, partialTrace_apply]
  rfl

/-- The extension argument works even for dependent families and zero vectors.
Equal Gram matrices force precisely the same linear relations. -/
private theorem extend_gram {V I : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] (x y : I → V)
    (h : ∀ i j, inner ℂ (x i) (x j) = inner ℂ (y i) (y j)) :
    ∃ U : V ≃ₗᵢ[ℂ] V, ∀ i, U (x i) = y i := by
  let f := Finsupp.linearCombination ℂ x
  let g := Finsupp.linearCombination ℂ y
  have preserved (a b : I →₀ ℂ) : inner ℂ (f a) (f b) = inner ℂ (g a) (g b) := by
    simp only [f, g, Finsupp.linearCombination_apply, Finsupp.sum_inner,
      Finsupp.inner_sum, inner_smul_left, inner_smul_right, h]
  have descends (a b : I →₀ ℂ) (he : f a = f b) : g a = g b := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← inner_self_eq_zero (𝕜 := ℂ), ← preserved, map_sub, he,
      sub_self, inner_zero_left]
  obtain ⟨lift, hl⟩ :=
    f.rangeRestrict.exists_rightInverse_of_surjective f.range_rangeRestrict
  have section_eq (v : LinearMap.range f) : f (lift v) = (v : V) :=
    congrArg Subtype.val (DFunLike.congr_fun hl v)
  have hg (v w : LinearMap.range f) :
      inner ℂ ((g.comp lift) v) ((g.comp lift) w) = inner ℂ v w := by
    rw [LinearMap.comp_apply, LinearMap.comp_apply, ← preserved, section_eq, section_eq]
    rfl
  let T := (g.comp lift).isometryOfInner hg
  refine ⟨T.extend.toLinearIsometryEquiv rfl, fun i => ?_⟩
  let a := Finsupp.single i (1 : ℂ)
  have applied : T.extend (f a) = g a := by
    change T.extend ((f.rangeRestrict a : LinearMap.range f) : V) = _
    rw [T.extend_apply]
    exact descends _ _ (section_eq (f.rangeRestrict a))
  change T.extend (x i) = _
  simpa [a, f, g] using applied

abbrev LocalUnitary (A : Type*) [Fintype A] :=
  EuclideanSpace ℂ A ≃ₗᵢ[ℂ] EuclideanSpace ℂ A

/-- Unitary equivalence of purifications in the DDF partial-trace convention. -/
theorem local_unitary_iff (t u : B × A → ℂ) :
    (∃ U : LocalUnitary A, ∀ i, U (slice t i) = slice u i) ↔ outside t = outside u := by
  constructor
  · rintro ⟨U, h⟩
    ext i j
    rw [outside_entry, outside_entry, ← h, ← h, U.inner_map_map]
  · intro h
    apply extend_gram
    intro i j
    rw [← outside_entry, ← outside_entry, h]

/-- A single coherent operation per control value, including one common
phase convention across all branches. No assumption of a readable record. -/
def CanReset (t : X → B × A → ℂ) (s : X → D) (u : B × A → ℂ) : Prop :=
  ∃ U : D → LocalUnitary A, ∀ x i, U (s x) (slice (t x) i) = slice u i

/-- The two obstacles are independent. Privacy is required of the entire
inaccessible subsystem. The signal must separate any unequal input tags. -/
theorem reset_iff (t : X → B × A → ℂ) (s : X → D) (u : B × A → ℂ) :
    CanReset t s u ↔
      (∀ x, outside (t x) = outside u) ∧ (∀ x y, s x = s y → t x = t y) := by
  constructor
  · rintro ⟨U, h⟩
    refine ⟨fun x => (local_unitary_iff _ _).mp ⟨U (s x), h x⟩, ?_⟩
    intro x y he
    funext z
    have e := (U (s y)).injective (show U (s y) (slice (t x) z.1) =
        U (s y) (slice (t y) z.1) by rw [← he, h, he, h])
    exact congrArg (fun v : EuclideanSpace ℂ A => v z.2) e
  · rintro ⟨priv, separates⟩
    have one (d : D) :
        ∃ V : LocalUnitary A, ∀ x, s x = d → ∀ i, V (slice (t x) i) = slice u i := by
      by_cases used : ∃ y, s y = d
      · obtain ⟨y, hy⟩ := used
        obtain ⟨V, hV⟩ := (local_unitary_iff _ _).mpr (priv y)
        exact ⟨V, fun x hx i => by rw [separates x y (hx.trans hy.symm), hV]⟩
      · exact ⟨LinearIsometryEquiv.refl ℂ _, fun x hx => (used ⟨x, hx⟩).elim⟩
    choose U h using one
    exact ⟨U, fun x => h (s x) x rfl⟩

end Repair


section Bell

/-- Two complete marginal density matrices provided separately. This does
not include the correlation of outcomes on matched trials. -/
def marginals (b : Bool) : Operator Bool × Operator Bool :=
  (partialTrace (projector (bellKet b)), probeMarginal (projector (bellKet b)))

/-- Compare with the minus Bell vector by an ideal joint projection. -/
theorem joint_readout (b : Bool) :
    (projector (bellKet true) * projector (bellKet b)).trace = if b then 1 else 0 := by
  cases b
  · rw [projector, projector, vecMulVec_mul_vecMulVec,
      dotProduct_comm (star (bellKet true)), distributed_record.2.1, zero_smul, trace_vecMulVec]
    simp
  · rw [← pow_two]
    exact projector_purity (bell_normalized true)

theorem report_collision {D : Type*} (report : Operator Bool × Operator Bool → D) :
    report (marginals false) = report (marginals true) := by
  simp only [marginals, reduced_bell, probeMarginal_bell]

/-- The choice of operation matters. Even both local state descriptions
together will not supply a control for exact coherent reset. -/
theorem bell_control_iff {D : Type*} (s : Bool → D) :
    CanReset bellKet s (bellKet false) ↔ s false ≠ s true := by
  rw [reset_iff]
  constructor
  · rintro ⟨_, separates⟩ he
    exact bell_phase_collision.1 (congrArg projector (separates false true he))
  · intro ne
    refine ⟨fun b => (reduced_bell b).trans (reduced_bell false).symm, ?_⟩
    intro x y h
    cases x <;> cases y
    · rfl
    · exact (ne h).elim
    · exact (ne h.symm).elim
    · rfl

theorem no_reset_from_marginals {D : Type*} (report : Operator Bool × Operator Bool → D) :
    ¬ CanReset bellKet (report ∘ marginals) (bellKet false) :=
  fun h => (bell_control_iff _).mp h (report_collision report)

/-- Order of registers is source, untouched B, accessible A. -/
abbrev Registers := Bool × (Bool × Bool)

def phase (z : Registers) : ℂ := if z.1 && z.2.2 then -1 else 1

def gate : Operator Registers := diagonal phase

theorem gate_unitary : IsUnitary gate := by
  have h : gateᴴ = gate := by
    ext i j
    by_cases eq : i = j
    · subst j
      simp [gate, phase]
      split <;> simp
    · simp [gate, eq, Ne.symm eq]
  rw [IsUnitary, h, gate, diagonal_mul_diagonal]
  have k : (fun i => phase i * phase i) = fun _ : Registers => (1 : ℂ) := by
    funext i
    unfold phase
    split <;> simp
  rw [k, diagonal_one]

/-- Valid for arbitrary source amplitudes, hence also coefficient by
coefficient in an untouched reference. No measurement or choice of outcome. -/
theorem exact_join (v : Bool → ℂ) :
    gate *ᵥ (fun z : Registers => v z.1 * bellKet z.1 z.2) =
    fun z : Registers => v z.1 * bellKet false z.2 := by
  funext z
  rcases z with ⟨b,i,j⟩
  cases b <;> cases i <;> cases j <;> simp [gate, mulVec_diagonal, phase, bellKet, qubitKet]

/-- The source return test changes from one half to certainty even though
both individual tag marginals were maximally mixed on either branch. -/
theorem return_gain :
    plusReturn (coupled (tagState bellKet)) = 1/2 ∧
    plusReturn (coupled (tagState (fun _ => bellKet false))) = 1 := by
  refine ⟨distributed_record.2.2.2, ?_⟩
  rw [unchanged_tag _ (bell_normalized false)]
  exact reversal_distinguishes.1

end Bell

section Blind

open scoped ComplexOrder

/-- For a fixed operation on A, use the same complex-linear map on each
B-indexed matrix block. This includes local channels with a discarded
ancilla. The map receives no branch signal. -/
def blind (F : Operator Bool →ₗ[ℂ] Operator Bool) (b : Bool) : Operator (Bool × Bool) :=
  fun i j => F ((projector (bellKet b)).submatrix (Prod.mk i.1) (Prod.mk j.1)) i.2 j.2

def score (m : Operator (Bool × Bool)) : ℝ :=
  (m * projector (bellKet false)).trace.re

private theorem minus_cell (i j : Bool) :
    (qubitState true).matrix i j = if i = j then 1/2 else -(1/2 : ℂ) := by
  change qubitKet true i * star (qubitKet true j) = _
  have h : qubitKet false false * star (qubitKet false true) = 1/2 := initial_coherence
  cases i <;> cases j <;> simpa [qubitKet] using h

private theorem bell_trace (m : Operator (Bool × Bool)) :
    (m * projector (bellKet false)).trace =
    (m (false,false) (false,false) + m (false,false) (true,true) +
      m (true,true) (false,false) + m (true,true) (true,true)) / 2 := by
  rw [← coupled_qubit]
  simp [Matrix.trace, Matrix.diag, Matrix.mul_apply, Fintype.sum_prod_type,
    coupled_apply, plus_entry]
  ring

/-- The two signs contribute opposite off-diagonal blocks after *any*
fixed local linear map. Only two diagonal probabilities survive the sum. -/
private theorem score_sum (F : Operator Bool →ₗ[ℂ] Operator Bool) :
    score (blind F false) + score (blind F true) =
      ((blind F false) (false,false) (false,false) + (blind F false) (true,true) (true,true)).re := by
  have block (i j : Bool) :
      (projector (bellKet true)).submatrix (Prod.mk i) (Prod.mk j) =
      if i = j then (projector (bellKet false)).submatrix (Prod.mk i) (Prod.mk j)
      else -(projector (bellKet false)).submatrix (Prod.mk i) (Prod.mk j) := by
    rw [← coupled_qubit, ← coupled_qubit]
    ext a b
    cases i <;> cases j <;> cases a <;> cases b <;>
      simp [submatrix_apply, coupled_apply, minus_cell, plus_entry]
  rw [score, score, ← Complex.add_re, bell_trace, bell_trace]
  apply congrArg Complex.re
  simp [blind, block]
  ring

/-- A sharp worst-case limit even without requiring reversibility.
For the inequality it suffices that the plus input alone gives a density. -/
theorem blind_ceiling (F : Operator Bool →ₗ[ℂ] Operator Bool)
    (pos : (blind F false).PosSemidef) (norm : (blind F false).trace = 1) :
    min (score (blind F false)) (score (blind F true)) ≤ 1 / 2 := by
  have a := (Complex.nonneg_iff.mp (pos.diag_nonneg (i := (false,true)))).1
  have b := (Complex.nonneg_iff.mp (pos.diag_nonneg (i := (true,false)))).1
  have tr := congrArg Complex.re norm
  simp [Matrix.trace, Matrix.diag, Fintype.sum_prod_type] at tr
  have total := score_sum F
  rw [Complex.add_re] at total
  linarith [min_le_left (score (blind F false)) (score (blind F true)),
    min_le_right (score (blind F false)) (score (blind F true))]

/-- Computational-basis measurement on A with the outcome discarded. -/
def pinch : Operator Bool →ₗ[ℂ] Operator Bool where
  toFun m := diagonal (fun i => m i i)
  map_add' m n := by ext i j; by_cases h : i = j <;> simp [h]
  map_smul' c m := by ext i j; by_cases h : i = j <;> simp [h]

theorem blind_attainment (b : Bool) :
    blind pinch b = dephased ∧ score (blind pinch b) = 1 / 2 := by
  have eq : blind pinch b = dephased := by
    ext ⟨i, j⟩ ⟨k, l⟩
    cases b <;> cases i <;> cases j <;> cases k <;> cases l <;>
      simp [blind, pinch, ← coupled_qubit, coupled_apply, plus_entry, minus_cell,
        dephased, mixedQubit]
  refine ⟨eq, ?_⟩
  rw [eq, score, bell_trace]
  norm_num [dephased, coupled_apply, mixedQubit, diagonal_apply]

end Blind

section Third

private theorem fixed_two : (starRingEnd ℂ) 2 = 2 := by
  rw [show (2 : ℂ) = 1 + 1 by norm_num, map_add, map_one]

/-- A coherent third register C controls a sign on the B,A pair.
With the extra coupling switched on, the source also changes C's phase.
The register order is (B,C),A. All four nonzero entries have modulus 1/2. -/
def triple (extra b : Bool) (z : (Bool × Bool) × Bool) : ℂ :=
  if z.1.1 = z.2 then
    if (z.1.1 && (b ^^ z.1.2)) ^^ (extra && b && z.1.2) then -(1/2) else 1/2
  else 0

theorem triple_basis (extra : Bool) :
    (∀ b, triple extra b ⬝ᵥ star (triple extra b) = 1) ∧
      triple extra false ⬝ᵥ star (triple extra true) = 0 := by
  constructor
  · intro b
    cases extra <;> cases b <;> norm_num [dotProduct, Fintype.sum_prod_type, triple, fixed_two]
  · cases extra <;> norm_num [dotProduct, Fintype.sum_prod_type, triple]

def accessible (t : (Bool × Bool) × Bool → ℂ) : Operator Bool :=
  partialTrace ((projector t).submatrix Prod.swap Prod.swap)

/-- Every individual reduced state passes the strongest possible
single-register comparison, on either branch in either experiment. -/
theorem singles_private (extra b : Bool) :
    accessible (triple extra b) = mixedQubit ∧
    partialTrace (outside (triple extra b)) = mixedQubit ∧
    probeMarginal (outside (triple extra b)) = mixedQubit := by
  refine ⟨?_, ?_, ?_⟩ <;> ext i j <;>
    cases extra <;> cases b <;> cases i <;> cases j <;>
    norm_num [accessible, probeMarginal, outside, partialTrace_apply, submatrix_apply,
      projector, vecMulVec_apply, triple, mixedQubit, diagonal_apply, Fintype.sum_prod_type, fixed_two]

/-- Looking at B and C together reveals the obstruction in just one cell. -/
theorem outside_contrast (extra b : Bool) :
    outside (triple extra b) (false, false) (false, true) =
      if extra && b then -(1/4) else 1/4 := by
  cases extra <;> cases b <;>
    norm_num [outside, partialTrace_apply, projector, vecMulVec_apply, triple, fixed_two]

/-- Even with full source control, a distinguishing B,C correlation rules
out every common target under reversible action on A. -/
theorem third_register_boundary (extra : Bool) :
    (∃ target, CanReset (triple extra) id target) ↔ extra = false := by
  constructor
  · rintro ⟨target, h⟩
    have p := ((reset_iff _ _ _).mp h).1
    have eq := congrArg (fun m : Operator (Bool × Bool) => m (false, false) (false, true))
      ((p false).trans (p true).symm)
    cases extra
    · rfl
    · norm_num [outside_contrast] at eq
  · rintro rfl
    refine ⟨triple false false, (reset_iff _ _ _).mpr ⟨?_, fun _ _ h => congrArg _ h⟩⟩
    intro b
    cases b
    · rfl
    · ext ⟨i, j⟩ ⟨k, l⟩
      cases i <;> cases j <;> cases k <;> cases l <;>
        norm_num [outside, partialTrace_apply, projector, vecMulVec_apply, triple]

end Third


section People

open DDF.LawAndEthics.RestorativeVsRetributiveJurisprudence
open DDF.Reality.JusticeRedressAndFinality (Wrongdoing)

variable {P E : Type*}

private theorem meeting_iff (v o : SignedAgreement P E Unit) (r : RiskScreen)
    (barred : Set (Wrongdoing P E)) (q : Proposal P E) :
    screened v o r barred q = .meeting ↔ MayConvene v o r barred q := by
  classical
  by_cases h : MayConvene v o r barred q <;> simp [screened, h]

/-- Hold the other party's entire record fixed. Exactly which joint
permissions can the offender complete by supplying their own free signature? -/
theorem one_party_can_complete_iff (v : SignedAgreement P E Unit) (r : RiskScreen)
    (barred : Set (Wrongdoing P E)) (q : Proposal P E) :
    (∃ o : SignedAgreement P E Unit, o.signer = q.incident.offender ∧
      screened v o r barred q = .meeting) ↔
    ConsentTo q.incident.victim q v ∧ q.incident ∉ barred ∧ q.venue ∉ dangerousRoutes r := by
  constructor
  · rintro ⟨o, who, h⟩
    obtain ⟨both, ok⟩ := (meeting_iff _ _ _ _ _).mp h
    rcases both with ⟨hv, _⟩ | ⟨ho, _⟩
    · exact ⟨hv, ok⟩
    · exact (q.distinct (who.symm.trans ho.1)).elim
  · rintro ⟨hv, ok⟩
    refine ⟨terms q.incident.offender q true, rfl, (meeting_iff _ _ _ _ _).mpr
      ⟨Or.inl ⟨hv, ?_⟩, ok⟩⟩
    exact ⟨rfl, rfl, Set.mem_singleton _, Set.mem_singleton _,
      ⟨rfl, trivial, fun _ hx => hx, fun _ hx => hx.1, ⟨(), trivial, trivial⟩, by simp [terms]⟩⟩

/-- No choice of a cooperating second signature can redirect the first
signer's assent to another proposal, even under a different screen. -/
theorem fixed_signature_unique (v : SignedAgreement P E Unit)
    (r r' : RiskScreen) (barred barred' : Set (Wrongdoing P E)) (q q' : Proposal P E)
    (first : ∃ o : SignedAgreement P E Unit, o.signer = q.incident.offender ∧
      screened v o r barred q = .meeting)
    (second : ∃ o : SignedAgreement P E Unit, o.signer = q'.incident.offender ∧
      screened v o r' barred' q' = .meeting) : q = q' :=
  ((one_party_can_complete_iff _ _ _ _).mp first).1.2.1.symm.trans
    ((one_party_can_complete_iff _ _ _ _).mp second).1.2.1

/-- A completed payment by the liable party changes an actual claim even
when the beneficiary declines all contact. The protocol does not give the
payer a replacement signature. A pledge alone is not a delivery. -/
theorem restitution_without_access [DecidableEq P] [DecidableEq E]
    (q : Proposal P E) (a : Accounts P E) (found : q.incident ∈ a.findings)
    (unpaid : 0 < a.owed q.incident) (v : SignedAgreement P E Unit)
    (decline : ¬ v.agreement.assented) :
    ∃ receipt : RestitutionReceipt q.incident,
      let history := [Action.deliverRestitution q.incident receipt]
      AuthorizedHistory a history ∧
      (a.run history).owed q.incident = 0 ∧
      a.received q.incident < (a.run history).received q.incident ∧
      (∀ other, other ≠ q.incident → (a.run history).owed other = a.owed other) ∧
      (∀ (r : RiskScreen) (barred : Set (Wrongdoing P E))
        (o : SignedAgreement P E Unit), screened v o r barred q = .protectedDistance) := by
  let w := q.incident
  let paid : RestitutionReceipt w := ⟨w.offender, w.victim, a.owed w, rfl, rfl, q.distinct⟩
  refine ⟨paid, ⟨found, trivial⟩, ?_, ?_, ?_, ?_⟩
  · simp [balance_after_history, delivered, Action.credit, paid, w, found]
  · rw [(gross_and_applied_after_history _ _ _).1]
    simpa [delivered, Action.credit, paid, w, found] using unpaid
  · exact fun other ne => (restitution_is_claim_specific a w other paid ne).1
  · intro r barred o
    have absent (p : P) : ¬ ConsentTo p q v := fun h => decline h.2.2.2.2.assent
    simp [screened, MayConvene, absent]

end People

end

end DDF.Explorations.Q01

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
