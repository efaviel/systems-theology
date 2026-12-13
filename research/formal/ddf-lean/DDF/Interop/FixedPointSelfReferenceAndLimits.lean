import DDF.Meta.KernelHygieneAndVacuityAudit
import Mathlib
import DDF.Foundations.ModalAndOntology
import DDF.Reality.TruthEncounterAndEpistemicLight

/-!
# Diagonal evaluation and internal reflection

A row that represents the transformed diagonal of an evaluation table yields
a fixed point at its own index. Three choices of transformation explain the
different conclusions below. Negation omits a predicate, negated quotation
prevents an internal truth definition, and guarded implication yields Löb's
rule for a provability operator.

The last argument takes place in an algebra of sentences modulo provable
equivalence. In that interpretation equality to the top element expresses
theoremhood. The hypotheses on provability and diagonalization are explicit.
-/

namespace DDF.Interop.FixedPointSelfReferenceAndLimits

universe u v w

section Tables

variable {A : Sort u} {Y : Sort v}

/-- Every function is represented by a row, with agreement at each input. -/
def PointSurjective (e : A → A → Y) : Prop :=
  ∀ g : A → Y, ∃ a : A, ∀ x : A, e a x = g x

theorem pointSurjective_iff_surjective (e : A → A → Y) :
    PointSurjective e ↔ Function.Surjective e := by
  constructor
  · intro h g
    obtain ⟨a, ha⟩ := h g
    exact ⟨a, funext ha⟩
  · intro h g
    obtain ⟨a, ha⟩ := h g
    exact ⟨a, congrFun ha⟩

/-- Self-application of a representing row gives the fixed point explicitly. -/
theorem fixedPoint_at_code (e : A → A → Y) (f : Y → Y) (a : A)
    (row : ∀ x, e a x = f (e x x)) : f (e a a) = e a a :=
  (row a).symm

/-- Lawvere's theorem, with independent universes and no choice of a coding function. -/
theorem lawvere_fixedPoint {e : A → A → Y} (h : PointSurjective e) (f : Y → Y) :
    ∃ y : Y, f y = y := by
  obtain ⟨a, row⟩ := h (fun x => f (e x x))
  exact ⟨e a a, fixedPoint_at_code e f a row⟩

/-- The omitted row is known even when equality of outputs is undecidable. -/
theorem omitted_diagonal (e : A → A → Y) (f : Y → Y) (free : ∀ y, f y ≠ y) :
    ∃ g : A → Y, ∀ a, g a ≠ e a a :=
  ⟨fun x => f (e x x), fun a => free (e a a)⟩

private theorem bool_not_free (b : Bool) : (!b) ≠ b := by cases b <;> decide

private theorem negation_free (p : Prop) : (¬ p) ≠ p :=
  fun h => iff_not_self (Iff.of_eq h.symm)

/-- Cantor's theorem for sets, using logical negation as the endomorphism. -/
theorem cantor_sets {X : Type u} (e : X → Set X) : ¬ Function.Surjective e := by
  intro h
  have rows : PointSurjective (fun a x => x ∈ e a) := by
    intro g
    obtain ⟨a, ha⟩ := h {x | g x}
    exact ⟨a, fun x => congrArg (fun s : Set X => x ∈ s) ha⟩
  obtain ⟨p, hp⟩ := lawvere_fixedPoint rows Not
  exact negation_free p hp

/-- Boolean complementation needs neither decidability on the index type nor choice. -/
theorem cantor_bool (e : A → A → Bool) : ¬ Function.Surjective e := by
  intro h
  obtain ⟨b, hb⟩ := lawvere_fixedPoint ((pointSurjective_iff_surjective e).2 h) Bool.not
  exact bool_not_free b hb

/-- Classically this is the entire boundary for a given table of total functions. -/
theorem pointSurjective_iff_nonempty_subsingleton (e : A → A → Y) :
    PointSurjective e ↔ Nonempty A ∧ Subsingleton Y := by
  classical
  constructor
  · intro h
    obtain ⟨a, _⟩ := h (fun x => e x x)
    refine ⟨⟨a⟩, ⟨fun y z => ?_⟩⟩
    by_contra hne
    let f (t : Y) := if t = y then z else y
    obtain ⟨t, ht⟩ := lawvere_fixedPoint h f
    by_cases hty : t = y
    · exact hne (by simpa [f, hty] using ht.symm)
    · exact hty (by simpa [f, hty] using ht.symm)
  · rintro ⟨⟨a⟩, hY⟩ g
    exact ⟨a, fun x => hY.elim (e a x) (g x)⟩

/-- The unit table realizes the hypothesis. An empty index cannot represent
even its own diagonal, including when the output type is empty. -/
theorem unit_and_empty_tables :
    PointSurjective (fun _ _ : Unit => ()) ∧
      ¬ PointSurjective (fun a _ : Empty => (nomatch a : Empty)) := by
  constructor
  · exact fun g => ⟨(), fun x => Subsingleton.elim () (g x)⟩
  · intro h
    obtain ⟨a, _⟩ := h id
    exact nomatch a

end Tables

section Categorical

open CategoryTheory CategoryTheory.Limits

/-- Generalized elements out of any object suffice. Taking the source to be
terminal recovers the usual statement about global points. Only the product
of the code object with itself is used. -/
theorem categorical_lawvere {C : Type u} [Category.{v} C] {S X Y : C}
    [HasBinaryProduct X X] (e : X ⨯ X ⟶ Y)
    (represent : ∀ g : X ⟶ Y, ∃ a : S ⟶ X, ∀ x : S ⟶ X, prod.lift a x ≫ e = x ≫ g)
    (f : Y ⟶ Y) : ∃ y : S ⟶ Y, y ≫ f = y := by
  obtain ⟨a, ha⟩ := represent (prod.lift (𝟙 X) (𝟙 X) ≫ e ≫ f)
  refine ⟨prod.lift a a ≫ e, ?_⟩
  simpa only [Category.assoc, prod.comp_lift_assoc, Category.comp_id] using (ha a).symm

end Categorical

/-! ## Quotation, substitution, and truth -/

/-- A unary formula can be pulled back along the syntactic diagonal. The law
specifies its truth on names of formulas. Quotation of a closed sentence
and naming an open formula may use different functions into the code type. -/
structure QuotedLanguage (Sentence : Type u) (Code : Type v) (Unary : Type w) where
  holds : Sentence → Prop
  quote : Sentence → Code
  name : Unary → Code
  subst : Unary → Code → Sentence
  pullDiagonal : Unary → Unary
  pull_spec : ∀ p q, holds (subst (pullDiagonal p) (name q)) ↔
    holds (subst p (quote (subst q (name q))))
  negate : Unary → Unary
  negate_spec : ∀ p c, holds (subst (negate p) c) ↔ ¬ holds (subst p c)

namespace QuotedLanguage

variable {Sentence : Type u} {Code : Type v} {Unary : Type w}
variable (L : QuotedLanguage Sentence Code Unary)

/-- The closed sentence obtained by substituting the pulled formula's own name. -/
def diagonalSentence (p : Unary) : Sentence :=
  L.subst (L.pullDiagonal p) (L.name (L.pullDiagonal p))

theorem diagonalSentence_spec (p : Unary) :
    L.holds (L.diagonalSentence p) ↔ L.holds (L.subst p (L.quote (L.diagonalSentence p))) :=
  L.pull_spec p (L.pullDiagonal p)

/-- A represented truth transformation has a fixed truth value. Its witness is
the truth of a specified sentence of the language. -/
theorem fixedPoint_of_truth_transform (p : Unary) (f : Prop → Prop)
    (rep : ∀ s, L.holds (L.subst p (L.quote s)) ↔ f (L.holds s)) :
    f (L.holds (L.diagonalSentence p)) = L.holds (L.diagonalSentence p) := by
  let e (q r : Unary) := L.holds (L.subst q (L.name r))
  apply fixedPoint_at_code e f (L.pullDiagonal p)
  intro q
  exact propext ((L.pull_spec p q).trans (rep (L.subst q (L.name q))))

/-- The liar for a proposed truth definition is computable from its syntax. -/
theorem liar_sentence (t : Unary) :
    L.holds (L.diagonalSentence (L.negate t)) ↔
      ¬ L.holds (L.subst t (L.quote (L.diagonalSentence (L.negate t)))) :=
  (L.diagonalSentence_spec (L.negate t)).trans (L.negate_spec t _)

/-- Abstract Tarski undefinability. The biconditional ranges over all closed
sentences, including the diagonal sentence of the negated candidate. -/
theorem tarski_undefinability (t : Unary) :
    ¬ ∀ s, L.holds (L.subst t (L.quote s)) ↔ L.holds s := by
  intro exactTruth
  apply negation_free (L.holds (L.diagonalSentence (L.negate t)))
  apply L.fixedPoint_of_truth_transform (L.negate t) Not
  exact fun s => (L.negate_spec t (L.quote s)).trans (not_congr (exactTruth s))

end QuotedLanguage

/-- A finite language with true and false sentences and constant unary formulas.
It implements diagonal substitution and negation by Boolean operations. -/
def constantLanguage : QuotedLanguage Bool Bool Bool where
  holds b := b = true
  quote := id
  name := id
  subst p _ := p
  pullDiagonal := id
  pull_spec _ _ := Iff.rfl
  negate := Bool.not
  negate_spec p _ := by cases p <;> decide

/-- An external truth test exists on the very same codes on which every
internal candidate fails. Both truth values actually occur. -/
theorem external_truth_for_constantLanguage :
    (∃ test : Bool → Bool, ∀ s, test (constantLanguage.quote s) = true ↔ constantLanguage.holds s) ∧
      (∀ t, ¬ ∀ s, constantLanguage.holds (constantLanguage.subst t (constantLanguage.quote s)) ↔
        constantLanguage.holds s) ∧ constantLanguage.holds true ∧ ¬ constantLanguage.holds false :=
  ⟨⟨id, fun _ => Iff.rfl⟩, constantLanguage.tarski_undefinability, rfl, Bool.noConfusion⟩

/-! ## Internal soundness and Löb's theorem -/

/-- In the provable-equivalence algebra, `box p` expresses provability of
`p`. Preservation of top, distribution, and positive introspection are the
derivability conditions. The last field requests just the guarded fixed
points used in Löb's argument. -/
structure DiagonalProvability (H : Type u) [HeytingAlgebra H] where
  box : H → H
  box_top : box ⊤ = ⊤
  distribute : ∀ p q, box (p ⇨ q) ≤ box p ⇨ box q
  introspect : ∀ p, box p ≤ box (box p)
  guarded : ∀ p, ∃ g, g = box g ⇨ p

namespace DiagonalProvability

variable {H : Type u} [HeytingAlgebra H] (P : DiagonalProvability H)

/-- Representing only the guarded diagonals already supplies the fixed
points for provability logic. Full point-surjectivity would force the
algebra of sentences to have at most one element. -/
theorem guarded_of_rows {A : Type v} (box : H → H) (e : A → A → H)
    (rows : ∀ p : H, ∃ a, ∀ x, e a x = box (e x x) ⇨ p) (p : H) :
    ∃ g, g = box g ⇨ p := by
  obtain ⟨a, ha⟩ := rows p
  exact ⟨e a a, (fixedPoint_at_code e (fun g => box g ⇨ p) a ha).symm⟩

/-- Necessitation and distribution lift every derivable entailment. -/
theorem box_mono : Monotone P.box := by
  intro p q hpq
  have h := P.distribute p q
  rw [himp_eq_top_iff.mpr hpq, P.box_top] at h
  exact himp_eq_top_iff.mp (top_le_iff.mp h)

/-- The internal Löb inequality boxes the reflection instance itself. -/
theorem loeb_inequality (p : H) : P.box (P.box p ⇨ p) ≤ P.box p := by
  obtain ⟨g, hg⟩ := P.guarded p
  have deduction : P.box g ≤ P.box (P.box g) ⇨ P.box p := by
    calc
      P.box g = P.box (P.box g ⇨ p) := congrArg P.box hg
      _ ≤ _ := P.distribute _ _
  have lift : P.box g ≤ P.box p := by
    exact (le_inf deduction (P.introspect g)).trans himp_inf_le
  have toGuard : (P.box p ⇨ p) ≤ g := (himp_le_himp_right lift).trans_eq hg.symm
  exact (P.box_mono toGuard).trans lift

/-- Löb's rule. Internal reflection at a sentence makes the sentence provable. -/
theorem loeb (p : H) (reflects : P.box p ≤ p) : p = ⊤ := by
  have h := P.loeb_inequality p
  rw [himp_eq_top_iff.mpr reflects, P.box_top] at h
  exact top_le_iff.mp (h.trans reflects)

/-- Exactly the theorems of the system have a provable local reflection instance. -/
theorem internal_reflection_iff (p : H) : (P.box p ⇨ p) = ⊤ ↔ p = ⊤ := by
  refine ⟨fun h => P.loeb p (himp_eq_top_iff.mp h), ?_⟩
  rintro rfl
  exact himp_top

/-- A certificate that entails consistency cannot be a theorem in a
nontrivial algebra. No semantic soundness assumption enters this proof. -/
theorem no_self_certifying_auditor [Nontrivial H] (cert : H)
    (coversFalse : cert ≤ P.box ⊥ ⇨ ⊥) : cert ≠ ⊤ := by
  intro hc
  have hcon : (P.box ⊥ ⇨ ⊥) = ⊤ := top_le_iff.mp (hc ▸ coversFalse)
  exact bot_ne_top ((P.internal_reflection_iff ⊥).mp hcon)

/-- A finite conjunction of audit obligations is provable precisely when
each sentence under review is already a theorem. -/
theorem finite_audit_iff (agenda : Finset H) :
    agenda.inf (fun p => P.box p ⇨ p) = ⊤ ↔ ∀ p ∈ agenda, p = ⊤ := by
  rw [← top_le_iff, Finset.le_inf_iff]
  exact forall_congr' fun p => forall_congr' fun _ => top_le_iff.trans (P.internal_reflection_iff p)

/-- For a finite algebra the universal internal audit is itself a sentence.
Its instance at false precludes a proof of the whole conjunction. -/
theorem finite_total_audit_unprovable [Fintype H] [Nontrivial H] :
    (Finset.univ : Finset H).inf (fun p => P.box p ⇨ p) ≠ ⊤ :=
  P.no_self_certifying_auditor _ (Finset.inf_le (Finset.mem_univ ⊥))

end DiagonalProvability

/-! ## Finite models for internal and external audits -/

open DDF.Foundations.ModalAndOntology (KripkeFrame)
open DDF.Reality.TruthEncounterAndEpistemicLight (ObjectiveTruth)

/-- The root `true` sees the terminal world `false`. -/
def auditFrame : KripkeFrame Bool where
  access w v := w = true ∧ v = false

private theorem terminal_box (p : Set Bool) : false ∈ auditFrame.box p :=
  fun _ edge => Bool.noConfusion edge.1

private theorem root_box (p : Set Bool) : true ∈ auditFrame.box p ↔ false ∈ p :=
  ⟨fun h => h false ⟨rfl, rfl⟩, fun hp _ edge => edge.2 ▸ hp⟩

/-- A concrete guarded fixed point on the frame. At the terminal world the
guard is automatic. At the root it depends only on the terminal value. -/
theorem auditFrame_guarded (p : Set Bool) :
    let g := auditFrame.box p ⇨ p
    g = auditFrame.box g ⇨ p := by
  dsimp only
  have terminal : false ∈ (auditFrame.box p ⇨ p) ↔ false ∈ p :=
    ⟨fun h => h (terminal_box p), fun hp _ => hp⟩
  ext w
  cases w <;> simp only [Set.mem_himp_iff, root_box, terminal_box, true_implies, terminal]

/-- All derivability and diagonalization hypotheses hold in a nontrivial
four-element algebra. The box distinguishes the root from the terminal world. -/
def frameProvability : DiagonalProvability (Set Bool) where
  box := auditFrame.box
  box_top := Set.eq_univ_of_forall fun _ _ _ => trivial
  distribute _ _ _ h hp v edge := h v edge (hp v edge)
  introspect p _ _ _ edge := edge.2 ▸ terminal_box p
  guarded := by
    let e (p q : Set Bool) := auditFrame.box (auditFrame.box q ⇨ q) ⇨ p
    apply DiagonalProvability.guarded_of_rows auditFrame.box e
    intro p
    refine ⟨p, fun q => ?_⟩
    exact congrArg (fun s => auditFrame.box s ⇨ p) (auditFrame_guarded q)

/-- Consistency is true at the designated root and fails at the terminal
world. Global theoremhood therefore differs from truth at the root. -/
theorem consistency_at_root_only :
    let con := frameProvability.box ⊥ ⇨ (⊥ : Set Bool)
    ObjectiveTruth true con ∧ ¬ ObjectiveTruth false con ∧ con ≠ ⊤ := by
  dsimp only
  refine ⟨?_, ?_, frameProvability.no_self_certifying_auditor _ le_rfl⟩
  · exact fun h => (root_box ∅).mp h
  · exact fun h => h (terminal_box ∅)

/-- Finite truth-table syntax. The two sentence codes are Boolean constants.
Implication and conjunction are computed by their Boolean operations.
The certificate is the conjunction of reflection at both sentence codes. -/
def finiteSoundnessCode (check : Bool → Bool) : Bool :=
  [false, true].all fun s => !(check s) || s

theorem finiteSoundnessCode_spec (check : Bool → Bool) :
    finiteSoundnessCode check = true ↔ ∀ s, check s = true → s = true := by
  cases hf : check false <;> simp [finiteSoundnessCode, Bool.forall_bool, hf]

/-- The identity checker proves its exact finite soundness statement.
The same syntax has no sentence identifying itself with its own rejection. -/
theorem finite_checker_self_certifies :
    id (finiteSoundnessCode id) = true ∧
      (∀ s : Bool, id s = true → s = true) ∧ ¬ ∃ g : Bool, g = !(id g) := by
  refine ⟨(finiteSoundnessCode_spec id).2 (fun _ h => h), fun _ h => h, ?_⟩
  rintro ⟨g, hg⟩
  exact bool_not_free g hg.symm

/-- A checker accepting everything also accepts its soundness certificate.
Its certificate evaluates to false, witnessed by the false sentence itself. -/
theorem unsound_checker_accepts_certificate :
    let check := fun _ : Bool => true
    check (finiteSoundnessCode check) = true ∧ finiteSoundnessCode check = false ∧
      ∃ s : Bool, check s = true ∧ s = false :=
  ⟨rfl, rfl, false, rfl, rfl⟩

/-! ## How much agreement does diagonal evaluation require? -/

section Filtered

open Filter MeasureTheory

/-- Eventual row agreement suffices when each row's filter lets agreement
be specialized at the row's own index. -/
theorem lawvere_of_eventual_rows {A : Type u} {Y : Type v}
    (e : A → A → Y) (L : A → Filter A) (atSelf : ∀ a, pure a ≤ L a)
    (rows : ∀ g : A → Y, ∃ a, e a =ᶠ[L a] g) (f : Y → Y) :
    ∃ y, f y = y := by
  obtain ⟨a, ha⟩ := rows (fun x => f (e x x))
  exact ⟨e a a, (eventually_pure.mp (ha.filter_mono (atSelf a))).symm⟩

/-- Under a point mass, constant rows already represent every Boolean
predicate almost everywhere. The represented complement still has no fixed
point, since the discarded input can be the code of the representing row. -/
theorem dirac_rows_countermodel :
    (∀ g : Bool → Bool, ∃ a : Bool, (fun _ : Bool => a) =ᵐ[Measure.dirac false] g) ∧
      ¬ ∃ b : Bool, (!b) = b := by
  refine ⟨fun g => ⟨g false, ?_⟩, ?_⟩
  · change ∀ᶠ x in ae (Measure.dirac false), g false = g x
    rw [ae_dirac_eq, eventually_pure]
  · rintro ⟨b, hb⟩
    exact bool_not_free b hb

end Filtered

open scoped Matrix.Norms.Elementwise in
/-- Even restricting to differentiable maps leaves an explicit missing row
for any jointly differentiable real or complex matrix family. Adding the
identity to the diagonal preserves differentiability and produces a unit gap
in a specified diagonal entry at every candidate code. -/
theorem differentiable_matrix_omission {𝕜 : Type u} [RCLike 𝕜] {ι : Type v}
    [Fintype ι] [DecidableEq ι] (i : ι) (e : 𝕜 → 𝕜 → Matrix ι ι 𝕜)
    (he : Differentiable 𝕜 (fun z : 𝕜 × 𝕜 => e z.1 z.2)) :
    ∃ g : 𝕜 → Matrix ι ι 𝕜, Differentiable 𝕜 g ∧
      (∀ z, g z i i - e z z i i = 1) ∧ ∀ a, g ≠ e a := by
  let g (z : 𝕜) := e z z + 1
  have hd : Differentiable 𝕜 (fun z => e z z) :=
    he.comp (differentiable_id.prodMk differentiable_id)
  have gap (z : 𝕜) : g z i i - e z z i i = 1 := by
    simp [g, Matrix.add_apply]
  have hg : Differentiable 𝕜 g :=
    (differentiable_add_const_iff (𝕜 := 𝕜) (f := fun z : 𝕜 => e z z) (1 : Matrix ι ι 𝕜)).2 hd
  refine ⟨g, hg, gap, ?_⟩
  intro a ha
  have h := gap a
  rw [ha, sub_self] at h
  exact zero_ne_one h

#ddf_audit_axioms

end DDF.Interop.FixedPointSelfReferenceAndLimits
