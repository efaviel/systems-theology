import DDF.Theology.NewCreationResurrectionAndContinuity
import DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting

/-!
# Q18. A name on a white stone

Does Revelation 2:17 promise something that cannot be copied even in principle?
Suppose someone reconstructs my body, brain, memories, personality and every
available physical state exactly. Would the reconstruction know the new name?

If I can recall the inscription from the state that gets copied, the second
voice can give the same answer. Under an evidence model with the same
alternatives, both can even know which inscription it is. Yet if Christ gave
this particular gift to me, the copy's equally vivid memory of receiving it
does not make that first-person claim true. There is a cost on my side too.
If I take the copy seriously as a possible location of my own point of view,
our common memory alone cannot certify even to me that I am the recipient.

The promise to Pergamum couples a very public summons to hear with the hidden
manna, a stone given to the victor, and a name known only by the receiver.
I read the force of the gift as Christ acknowledging this person in a way
the person can recognize. His fidelity to the one who held fast in 2:13 is
at stake. The speaker's earlier "my name" there, his own new name written
on a victor in 3:12, and a private name alongside public titles in 19:12-16
leave the referent open. Christ could disclose himself to the receiver.
A unique act of address need not supply a different spelling for every person.
The verse does not quantify over every physically possible future copier.

The systems theology premise here is conditional. For one gift promised to
a particular earlier person, let its rightful claimant be that same bearer.
DDF derives nonbranching from nonempty transmitted trace inventories and
exclusive ownership at each end. It does not derive that criterion from a
brain scan. Its ReplacementCopy compares memory and two burdens at every age,
far less than a complete physical state in some respects and far more than
a snapshot in time. The unrestricted view lemmas also apply to a larger state
if it really is equal. Copying actual ownership of one exclusive trace into
two distinct arrivals contradicts this model. If only one successor appears,
DDF's solitary_causal_copy_underdetermines_identity allows both continuation
and replacement on the same production history. The reconstruction might be
me. Neither divine address nor its exclusivity is assumed in the text model.

For the stronger reading, ask what it costs for exactly the recipients to
identify the inscription in every trial. Fix the common record and suppose k
names remain possible. For finite k one needs at least two alternatives and
k + 1 distinguishable further experiences within this class. The extra value
can stand for silence to every outsider. These conditions suffice if a channel
can be routed by receipt. Routing is a premise of the construction. No channel
can restore secrecy if a readable spelling is already in the common record.
By contrast one authenticated yes or no about a single departing trace can
suffice to settle "was this given to me?" even when everybody can read it.

The quantum test permits an exact reader to change its source arbitrarily.
Once the answer is a definite orthogonal record, an explicit isometry copies
that answer. Distinct answers require orthogonal inputs. A universal exact
cloner for unknown qubits still fails. This says nothing about a particular
known preparation being made twice or about a name being a quantum state.
The remaining question is what the receiver actually has access to. Test a
proposed account by letting the copy replay every signal it calls private,
then ask which observation still separates the two histories. No physics here
shows that the imagined reconstruction is feasible or identifies such a signal.

Primary texts, World English Bible, and quantum comparison:
https://ebible.org/eng-web/REV02.htm (2:12-17)
https://ebible.org/eng-web/REV03.htm (3:12)
https://ebible.org/eng-web/REV19.htm (19:11-16)
https://arxiv.org/abs/quant-ph/9511010 (Barnum et al., broadcasting)
https://arxiv.org/abs/quant-ph/9705046 (Gisin and Massar, optimal cloning)
-/

namespace DDF.Explorations.Q18

open DDF.Theology.NewCreationResurrectionAndContinuity

section Address

variable {A B V O Event Bond : Type*}

/-- Certainty relative to a fixed set of possible perspectives. An observer's
report may be a much coarser function of the evidence. -/
def Sure (view : B → V) (fact : B → Prop) (b : B) : Prop :=
  ∀ d, view d = view b → fact d

/-- In a fixed history, all candidates for the same promise are considered.
Nonbranching follows from DDF's inventories, independently of the view. -/
theorem recognition_iff (p : Passage A B) (a : A) (view : B → V) (b : B) :
    Sure view (p.sameBearer a) b ↔
      p.sameBearer a b ∧ ∀ d, view d = view b → d = b := by
  constructor
  · intro h
    have own := h b rfl
    exact ⟨own, fun d hd => p.partialMatching.noSplit
      ((p.continuity_tests a d).1.mp (h d hd)) ((p.continuity_tests a b).1.mp own)⟩
  · rintro ⟨own, separate⟩ d hd
    exact (separate d hd).symm ▸ own

/-- Access to a trace means checking actual possession, a stronger operation
than reading a copied assertion about it. No claim of human access is made. -/
theorem one_trace_suffices (p : Passage A B) (a : A) (t : p.Trace)
    (ht : t ∈ p.departing a) (b : B) :
    Sure (fun d => t ∈ p.arriving d) (p.sameBearer a) b ↔ p.sameBearer a b := by
  rw [recognition_iff]
  refine ⟨And.left, fun own => ⟨own, ?_⟩⟩
  intro d hd
  have here : t ∈ p.arriving b := ((p.continuity_tests a b).1.mp own).2.1 ▸ ht
  exact p.separateArrivals (Eq.mpr hd here) here

def archive (r : RenewedPhase B Event Bond) (b : B) : ℕ → Record B Event Bond :=
  fun age => r.memory age b

/-- A correct memory-derived report can be preserved while its first-person
attribution fails. With both perspectives live, even the original lacks
certainty of being the recipient from this evidence alone. -/
theorem replacement_and_recognition {p : Passage A B} {e : EarthlyPhase A Event Bond}
    {r : RenewedPhase B Event Bond} {a : A} {b d : B}
    (restored : Resurrection p e r a b) (copy : ReplacementCopy p r a d)
    (access : (ℕ → Record B Event Bond) → V) (report : V → O) :
    Remembers p e r a d ∧ ¬ p.sameBearer a d ∧
    report (access (archive r b)) = report (access (archive r d)) ∧
    ¬ Sure (access ∘ archive r) (p.sameBearer a) b := by
  obtain ⟨other, edge, alike, apart⟩ := copy
  obtain rfl := p.partialMatching.noSplit edge restored.1.1
  have eq : archive r other = archive r d := funext fun age => (alike age).1
  have outside : ¬ p.sameBearer a d :=
    fun own => apart (p.partialMatching.noSplit edge ((p.continuity_tests ..).1.mp own))
  exact ⟨restored.1.2.of_memory_eq p e r (fun age => (alike age).1), outside,
    congrArg (report ∘ access) eq, fun h => outside (h d (congrArg access eq.symm))⟩

/-- A DDF population realizes both sides of the evidence comparison. -/
theorem one_trace_beats_the_archive (delay : ℕ) :
    let p := Witness.passage delay
    let r := Witness.population delay
    ¬ Sure (archive r) (p.sameBearer false) (some false) ∧
      Sure (fun d => false ∈ p.arriving d) (p.sameBearer false) (some false) := by
  obtain ⟨restored, copy, _⟩ := Witness.restored_victim_and_fresh_copy delay
  refine ⟨(replacement_and_recognition restored copy id id).2.2.2, ?_⟩
  exact (one_trace_suffices (Witness.passage delay) false false rfl _).mpr
    (((Witness.passage delay).continuity_tests ..).1.mpr restored.1.1)

end Address

section Text

variable {N B X S : Type*}

/-- The common record may encode all reconstructible state. The second
observation includes any further information, including self-location.
Both the possible name and the observer vary in the alternatives. -/
def KnowsText (common : N → X) (extra : N → B → S) (n : N) (b : B) : Prop :=
  ∀ m d, common m = common n → extra m d = extra n b → m = n

/-- A strong reading to test. The actual recipient relation is an arbitrary
predicate. Several people could receive gifts with the same content. -/
def Exclusive (common : N → X) (extra : N → B → S) (receives : B → Prop) : Prop :=
  ∀ n b, KnowsText common extra n b ↔ receives b

theorem copied_evidence {common : N → X} {extra : N → B → S} {n m : N} {b d : B}
    (hc : common m = common n) (he : extra m d = extra n b)
    (h : KnowsText common extra n b) : KnowsText common extra m d := by
  intro k j h₁ h₂
  exact (h k j (h₁.trans hc) (h₂.trans he)).trans (h m d hc he).symm

/-- A reliable decoder for the shared record gives the spelling to every
observer, whatever other information they receive. -/
theorem public_recall {common : N → X} (read : X → N)
    (accurate : Function.LeftInverse read common) (extra : N → B → S) (n : N) (b : B) :
    KnowsText common extra n b :=
  fun _ _ eq _ => accurate.injective eq

private theorem same_code {common : N → X}
    (enc : ∀ x, Option {n : N // common n = x} ↪ S) {x y : X}
    (a : Option {n : N // common n = x}) (b : Option {n : N // common n = y})
    (eq : x = y) (h : enc x a = enc y b) :
    a.map Subtype.val = b.map Subtype.val := by
  subst y
  exact congrArg (Option.map Subtype.val) ((enc x).injective h)

/-- The extra signal alphabet must fit one code per candidate plus one spare
in each common-record class. The spare cannot conceal a singleton class.
Surjectivity just restricts the record type to observations that occur. -/
theorem exclusive_iff {common : N → X} (seen : Function.Surjective common)
    {receives : B → Prop} {i o : B} (inside : receives i) (outside : ¬ receives o) :
    (∃ extra : N → B → S, Exclusive common extra receives) ↔
      (∀ n, ∃ m, common m = common n ∧ m ≠ n) ∧
      ∀ x, Nonempty (Option {n : N // common n = x} ↪ S) := by
  classical
  constructor
  · rintro ⟨extra, priv⟩
    constructor
    · intro n
      by_contra fail
      apply outside
      apply (priv n o).mp
      intro m _ eq _
      exact Classical.byContradiction fun ne => fail ⟨m, eq, ne⟩
    · intro x
      obtain ⟨k, hk⟩ := seen x
      have sep (q : {n : N // common n = x}) : extra k o ≠ extra q.val i := by
        intro eq
        exact outside ((priv k o).mp (copied_evidence (hk.trans q.property.symm)
          eq ((priv q.val i).mpr inside)))
      refine ⟨⟨fun z => z.elim (extra k o) (fun q => extra q.val i), ?_⟩⟩
      rintro (_ | s) (_ | t) h
      · rfl
      · exact (sep t h).elim
      · exact (sep s h.symm).elim
      · exact congrArg some (Subtype.ext (((priv t.val i).mpr inside) s.val i
          (s.property.trans t.property.symm) h))
  · rintro ⟨multiple, fits⟩
    let enc := fun x => Classical.choice (fits x)
    let slot (n : N) (b : B) : Option {m : N // common m = common n} :=
      if receives b then some ⟨n, rfl⟩ else none
    refine ⟨fun n b => enc (common n) (slot n b), ?_⟩
    intro n b
    constructor
    · intro h
      by_contra hb
      obtain ⟨m, eq, ne⟩ := multiple n
      apply ne
      apply h m b eq
      simpa only [slot, ite_eq_right hb] using congrArg (fun x => enc x none) eq
    · intro hb m d eq agree
      have key := same_code enc (slot m d) (slot n b) eq agree
      by_cases hd : receives d
      · simpa [slot, hd, hb] using key
      · simp [slot, hd, hb] at key

theorem finite_exclusive_iff [Fintype N] [Fintype S] [DecidableEq X]
    {common : N → X} (seen : Function.Surjective common)
    {receives : B → Prop} {i o : B} (inside : receives i) (outside : ¬ receives o) :
    (∃ extra : N → B → S, Exclusive common extra receives) ↔
      (∀ n, ∃ m, common m = common n ∧ m ≠ n) ∧
      ∀ x, Fintype.card {n : N // common n = x} + 1 ≤ Fintype.card S := by
  rw [exclusive_iff seen inside outside]
  apply and_congr_right'
  apply forall_congr'
  intro x
  rw [← Fintype.card_option]
  exact ⟨fun ⟨f⟩ => Fintype.card_le_of_injective f f.injective,
    Function.Embedding.nonempty_of_card_le⟩

/-- Actual countermodel to an inference from learning the name to being
its addressee. Both can read the name. Only the continuing victim can
truthfully claim the address. Her extra evidence here is a trace test. -/
theorem shared_text_personal_address (delay : ℕ) (n : N) :
    let p := Witness.passage delay
    let evidence := fun (_ : N) (d : Witness.Body) => false ∈ p.arriving d
    (∀ b, KnowsText id evidence n b) ∧
      Sure (evidence n) (p.sameBearer false) (some false) ∧
      ¬ Sure (evidence n) (p.sameBearer false) none ∧
      ¬ Exclusive id evidence (p.sameBearer false) := by
  intro p evidence
  have known := public_recall (common := @id N) id (fun _ => rfl) evidence n
  obtain ⟨_, _, noSource, _⟩ := Witness.restored_victim_and_fresh_copy delay
  exact ⟨known, (one_trace_beats_the_archive delay).2, fun h => noSource false (h none rfl),
    fun priv => noSource false ((priv n none).mp (known none))⟩

end Text

section Readout

open DDF.FrontierDiscovery.QuantumNoCloningAndNoBroadcasting
open scoped InnerProductSpace

noncomputable section

variable {I J N W : Type*} [Fintype I] [Fintype J] [Fintype N] [DecidableEq N]

def mark (n : N) : Ket N := EuclideanSpace.single n 1

/-- Copy the basis label by embedding the amplitudes on the diagonal. On a
superposition this produces a correlated state, generally not a tensor square. -/
def echo (J N : Type*) [Fintype J] [Fintype N] [DecidableEq N] :
    Ket (J × N) →ₗᵢ[ℂ] Ket ((J × N) × N) where
  toLinearMap :=
    { toFun := fun v => WithLp.toLp 2 (fun z => if z.1.2 = z.2 then v z.1 else 0)
      map_add' := by
        intro v w
        ext ⟨⟨j, n⟩, m⟩
        by_cases h : n = m <;> simp [h]
      map_smul' := by
        intro c v
        ext ⟨⟨j, n⟩, m⟩
        by_cases h : n = m <;> simp [h] }
  norm_map' := by
    intro v
    change ‖WithLp.toLp 2 (fun z : (J × N) × N =>
      if z.1.2 = z.2 then v z.1 else 0)‖ = ‖v‖
    rw [← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)]
    simp [PiLp.norm_sq_eq_of_L2, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun n _ => ?_
    rw [Finset.sum_eq_single n]
    · simp
    · intro m _ hn
      simp [Ne.symm hn]
    · simp

theorem echo_mark (v : Ket J) (n : N) :
    echo J N (tensor v (mark n)) = tensor (tensor v (mark n)) (mark n) := by
  ext ⟨⟨j, k⟩, m⟩
  change (if k = m then tensor v (mark n) (j, k) else 0) = _
  by_cases h : k = n
  · subst k
    by_cases hm : m = n <;> simp [mark, EuclideanSpace.single, hm, Ne.symm]
  · simp [mark, EuclideanSpace.single, h]

/-- Even a destructive reader with arbitrary leftover state yields copyable
answers. Nonorthogonal inputs cannot carry different certain answers for it. -/
theorem perfect_readout_repeats (reader : Ket I →ₗᵢ[ℂ] Ket (J × N))
    (state : W → Ket I) (residue : W → Ket J) (label : W → N)
    (read : ∀ w, reader (state w) = tensor (residue w) (mark (label w))) :
    (∀ w u, label w ≠ label u → ⟪state w, state u⟫_ℂ = 0) ∧
    ∃ twice : Ket I →ₗᵢ[ℂ] Ket ((J × N) × N), ∀ w,
      twice (state w) = tensor (tensor (residue w) (mark (label w))) (mark (label w)) := by
  constructor
  · intro w u ne
    rw [← reader.inner_map_map, read, read, inner_tensor]
    simp [mark, EuclideanSpace.inner_single_left, ne]
  · refine ⟨(echo J N).comp reader, fun w => ?_⟩
    change echo J N (reader (state w)) = _
    rw [read, echo_mark]

/-- In the very same two-register input, the recorded bit can be duplicated
for every underlying qubit. Even allowing consumption of that known bit as
the blank, no fixed linear device duplicates every normalized qubit. -/
theorem copy_bit_vs_qubit :
    (∃ U : Ket (Fin 2 × Fin 2) →ₗᵢ[ℂ] Ket ((Fin 2 × Fin 2) × Fin 2),
      ∀ (v : Qubit) (b : Fin 2), U (tensor v (mark b)) = tensor (tensor v (mark b)) (mark b)) ∧
    ∀ b : Fin 2, ¬ ∃ L : Ket (Fin 2 × Fin 2) →ₗ[ℂ] Ket (Fin 2 × Fin 2),
      ∀ v : Qubit, ‖v‖ = 1 → L (tensor v (mark b)) = tensor v v := by
  refine ⟨⟨echo _ _, fun v b => echo_mark v b⟩, ?_⟩
  rintro b ⟨L, h⟩
  exact no_universal_linear_cloner (mark b)
    ⟨L, h _ (six_unit 0), h _ (six_unit 1), h _ (six_unit 2)⟩

end

end Readout

#print axioms replacement_and_recognition
#print axioms one_trace_beats_the_archive
#print axioms public_recall
#print axioms finite_exclusive_iff
#print axioms shared_text_personal_address
#print axioms perfect_readout_repeats
#print axioms copy_bit_vs_qubit

end DDF.Explorations.Q18
