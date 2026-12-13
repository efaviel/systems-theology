import DDF.Groundings.FoundationGodelIncompletenessBridge

/-!
# A diagonal fixed point with access to its own code

Specializing a template at a name produces an object. An observer reads that
object, while a proposed behavior may inspect the object itself. A template
representing the proposed behavior along the diagonal yields a coincidence.
Keeping objects distinct from observations lets a program return its own
index and lets a sentence speak about its own provability.
-/

namespace DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel

universe u v w z

/-- Membership in the range asks for one row correct on every named template.
The resulting object is obtained by specializing that row at its own name. -/
theorem diagonalFixedPoint {Template : Type u} {Name : Type v} {Object : Type w}
    {Value : Type z} (specialize : Template → Name → Object) (name : Template → Name)
    (observe behavior : Object → Value)
    (represented : (fun q => behavior (specialize q (name q))) ∈
      Set.range (fun p q => observe (specialize p (name q)))) :
    ∃ x, observe x = behavior x := by
  obtain ⟨p, row⟩ := represented
  exact ⟨specialize p (name p), congrFun row p⟩

section Tables

open DDF.Interop.FixedPointSelfReferenceAndLimits
  (PointSurjective pointSurjective_iff_nonempty_subsingleton)

/-- A point-surjective evaluation table gives a fixed point of every endomorphism. -/
theorem lawvere {A : Type u} {Y : Type v} (table : A → A → Y)
    (total : PointSurjective table) (f : Y → Y) : ∃ y, f y = y := by
  obtain ⟨p, row⟩ := total (fun a => f (table a a))
  obtain ⟨y, hy⟩ := diagonalFixedPoint table id id f ⟨p, funext row⟩
  exact ⟨y, hy.symm⟩

/-- On inhabited sets of names, the singleton output gives the full set-level
model of row representation, and every such output is equivalent to it. -/
theorem lawvere_table_exists_iff (A : Type u) [Nonempty A] (Y : Type v) :
    (∃ table : A → A → Y, PointSurjective table) ↔ Nonempty (Y ≃ Unit) := by
  obtain ⟨a⟩ := ‹Nonempty A›
  constructor
  · rintro ⟨table, covers⟩
    have : Subsingleton Y := ((pointSurjective_iff_nonempty_subsingleton table).mp covers).2
    exact ⟨Equiv.ofBijective (fun _ : Y => ())
      ⟨fun _ _ _ => Subsingleton.elim _ _, fun _ => ⟨table a a, rfl⟩⟩⟩
  · rintro ⟨e⟩
    exact ⟨fun _ _ => e.symm (), fun _ => ⟨a, fun _ => e.injective (Subsingleton.elim _ _)⟩⟩

/-- Cantor's missing subset is specified even for an empty domain. -/
theorem cantor_omitted {A : Type u} (table : A → Set A) :
    {a | a ∉ table a} ∉ Set.range table := by
  rintro ⟨p, hp⟩
  let read (a b : A) : Prop := b ∈ table a
  have row (q : A) : read p q = ¬ read q q :=
    congrArg (fun s : Set A => q ∈ s) hp
  obtain ⟨truth, flips⟩ := diagonalFixedPoint read id id Not ⟨p, funext row⟩
  exact iff_not_self (Iff.of_eq flips)

theorem cantor {A : Type u} (table : A → Set A) : ¬ Function.Surjective table :=
  fun onto => cantor_omitted table (onto _)

open CategoryTheory CategoryTheory.Limits

/-- The product diagonal produces the represented arrow. Generalized points
may have any common source, including a terminal object for global points. -/
theorem lawvere_categorical {C : Type u} [Category.{v} C] {S X Y : C}
    [HasBinaryProduct X X] (e : X ⨯ X ⟶ Y)
    (rep : ∀ g : X ⟶ Y, ∃ p : S ⟶ X, ∀ q : S ⟶ X, prod.lift p q ≫ e = q ≫ g)
    (f : Y ⟶ Y) : ∃ y : S ⟶ Y, y ≫ f = y := by
  obtain ⟨p, row⟩ := rep (prod.lift (𝟙 X) (𝟙 X) ≫ e ≫ f)
  let app (a b : S ⟶ X) := prod.lift a b ≫ e
  obtain ⟨y, hy⟩ := diagonalFixedPoint app id id (fun t => t ≫ f) ⟨p, funext fun q => by
    simpa only [app, id_eq, Category.assoc, prod.comp_lift_assoc, Category.comp_id] using row q⟩
  exact ⟨y, hy.symm⟩

end Tables

section Programs

open Nat.Partrec (Code)
open Nat.Partrec.Code
open Encodable (encode)

/-- The parameter theorem compiles the diagonal pullback of a binary partial
recursive computation. The fixed program may be inspected as syntax by its body. -/
theorem programFixedPoint (body : Code → ℕ →. ℕ) (effective : Partrec₂ body) :
    ∃ c, eval c = body c := by
  let specializeSelf (m : ℕ) := curry (Denumerable.ofNat Code m) m
  have prepare : Computable specializeSelf :=
    primrec₂_curry.to_comp.comp (Computable.ofNat Code) Computable.id
  let pulled (m n : ℕ) := body (specializeSelf m) n
  have binary : Partrec₂ pulled :=
    (effective.comp (prepare.comp Computable.fst) Computable.snd).to₂
  obtain ⟨p, hp⟩ := exists_code.mp (Partrec₂.unpaired'.mpr binary)
  apply diagonalFixedPoint curry encode eval body
  refine ⟨p, ?_⟩
  funext q n
  simp [eval_curry, hp, Nat.unpaired, pulled, specializeSelf]

/-- A concrete intensional fixed point prints its own program number on every input. -/
theorem selfPrintingProgram : ∃ c : Code, ∀ n, eval c n = Part.some (encode c) := by
  obtain ⟨c, hc⟩ := programFixedPoint (fun c _ => Part.some (encode c))
    (Primrec.encode.to_comp.comp Computable.fst).partrec.to₂
  exact ⟨c, congrFun hc⟩

/-- A total classifier for a semantic property would let a program run the
opposite witness on either verdict. Nontriviality ranges over actual programs. -/
theorem rice (property : Set (ℕ →. ℕ)) {yes no : Code}
    (accepts : eval yes ∈ property) (rejects : eval no ∉ property) :
    ¬ ComputablePred (fun c => eval c ∈ property) := by
  classical
  intro classifier
  let switch (c : Code) := if eval c ∈ property then no else yes
  have chooseCode : Computable switch := by
    simpa only [switch, Bool.cond_decide] using
      Computable.cond classifier.decide (Computable.const no) (Computable.const yes)
  obtain ⟨c, hc⟩ := programFixedPoint (fun c => eval (switch c))
    (eval_part.comp (chooseCode.comp Computable.fst) Computable.snd).to₂
  by_cases verdict : eval c ∈ property
  · have same : eval c = eval no := by simpa [switch, verdict] using hc
    exact rejects (same ▸ verdict)
  · have same : eval c = eval yes := by simpa [switch, verdict] using hc
    exact verdict (same.symm ▸ accepts)

/-- The programs returning zero and one witness opposite sides of a single
input-output question. Even this question has no total computable classifier. -/
theorem returnsZeroAtZero_undecidable :
    ¬ ComputablePred (fun c : Code => eval c 0 = Part.some 0) := by
  apply rice {f | f 0 = Part.some 0} (yes := Code.const 0) (no := Code.const 1)
  · exact eval_const 0 0
  · change eval (Code.const 1) 0 ≠ Part.some 0
    simp [eval_const]

end Programs

section Syntax

open DDF.Interop.FixedPointSelfReferenceAndLimits (QuotedLanguage)

variable {Sentence : Type u} {Name : Type v} {Unary : Type w}
variable (L : QuotedLanguage Sentence Name Unary)

/-- Pullback along substitution compiles the row for each unary formula. -/
theorem semanticDiagonal (p : Unary) :
    ∃ s, L.holds s ↔ L.holds (L.subst p (L.quote s)) := by
  obtain ⟨s, hs⟩ := diagonalFixedPoint L.subst L.name L.holds
    (fun s => L.holds (L.subst p (L.quote s)))
    ⟨L.pullDiagonal p, funext fun q => propext (L.pull_spec p q)⟩
  exact ⟨s, Iff.of_eq hs⟩

/-- The diagonal for a negated test reverses that test's answer on its own name. -/
theorem liar (test : Unary) :
    ∃ s, L.holds s ↔ ¬ L.holds (L.subst test (L.quote s)) := by
  obtain ⟨s, hs⟩ := semanticDiagonal L (L.negate test)
  exact ⟨s, hs.trans (L.negate_spec test _)⟩

theorem tarski (test : Unary) : ¬ ∀ s, L.holds (L.subst test (L.quote s)) ↔ L.holds s := by
  intro correct
  obtain ⟨s, hs⟩ := liar L test
  exact iff_not_self ((correct s).trans hs)

/-- A sound proof system whose theoremhood is represented in the language
misses a true sentence and also fails to prove its negation. -/
theorem godel (provable : Sentence → Prop) (neg : Sentence → Sentence)
    (sound : ∀ s, provable s → L.holds s)
    (neg_spec : ∀ s, L.holds (neg s) ↔ ¬ L.holds s) (proofTest : Unary)
    (rep : ∀ s, L.holds (L.subst proofTest (L.quote s)) ↔ provable s) :
    ∃ s, L.holds s ∧ ¬ provable s ∧ ¬ provable (neg s) := by
  obtain ⟨s, hs⟩ := liar L proofTest
  have diagonal := hs.trans (not_congr (rep s))
  have unprovable : ¬ provable s := fun h => diagonal.mp (sound s h) h
  have truth := diagonal.mpr unprovable
  exact ⟨s, truth, unprovable, fun h => (neg_spec s).mp (sound _ h) truth⟩

end Syntax

section Arithmetic

open FFL FFL.FirstOrder FFL.FirstOrder.Arithmetic FFL.Entailment
open scoped FFL.FirstOrder.Arithmetic FFL.FirstOrder.Bounding
open DDF.Groundings.FoundationGodelIncompletenessBridge (arithmeticQuotation StandardTruth)

private theorem arithmeticTest (p : ArithmeticSemisentence 1) (s : ArithmeticSentence) :
    arithmeticQuotation.subst p (arithmeticQuotation.quote s) = p/[⌜s⌝] :=
  congrArg (fun t : ArithmeticTerm Empty => p/[t]) (Sentence.coe_quote s)

/-- No unary arithmetic formula defines truth of all sentences in the standard model. -/
theorem arithmetic_tarski : ¬ ∃ p : ArithmeticSemisentence 1,
    ∀ s : ArithmeticSentence, StandardTruth (p/[⌜s⌝]) ↔ StandardTruth s := by
  rintro ⟨p, correct⟩
  apply tarski arithmeticQuotation p
  intro s
  rw [arithmeticTest]
  exact correct s

private theorem holdsArithmeticTest (p : ArithmeticSemisentence 1) (s : ArithmeticSentence) :
    arithmeticQuotation.holds (arithmeticQuotation.subst p (arithmeticQuotation.quote s)) ↔
      (ℕ↓[ℒₒᵣ] ⊧ p/[⌜s⌝]) :=
  Iff.of_eq (congrArg arithmeticQuotation.holds (arithmeticTest p s))

private theorem representsProofs (T : ArithmeticTheory) [T.Δ₁] (s : ArithmeticSentence) :
    arithmeticQuotation.holds
      (arithmeticQuotation.subst (Bootstrapping.provable T).val (arithmeticQuotation.quote s)) ↔
        T ⊢ s := by
  have h := models_standardProvability_iff (T := T) (σ := s)
  simp only [standardProvability_def, Bootstrapping.provabilityPred] at h
  exact (holdsArithmeticTest (Bootstrapping.provable T).val s).trans h

/-- The arithmetic proof predicate represents genuine derivability. Truth in
the standard natural numbers supplies soundness for every theory modeled there. -/
theorem arithmetic_godel (T : ArithmeticTheory) [T.Δ₁] [ℕ↓[ℒₒᵣ] ⊧* T] :
    ∃ s : ArithmeticSentence, StandardTruth s ∧ Independent T s := by
  refine godel arithmeticQuotation (fun s => T ⊢ s) (fun s => ∼s)
    (fun _ h => models_of_provable inferInstance h) ?_ (Bootstrapping.provable T).val (representsProofs T)
  intro s
  change (ℕ↓[ℒₒᵣ] ⊧ ∼s) ↔ ¬ (ℕ↓[ℒₒᵣ] ⊧ s)
  exact Semantics.Not.models_not

/-- In particular the witnesses to incompleteness exist for Peano arithmetic. -/
theorem peano_godel : ∃ s : ArithmeticSentence, StandardTruth s ∧ Independent 𝗣𝗔 s :=
  arithmetic_godel 𝗣𝗔

/-- Proofs and refutations in an extension of arithmetic without induction
cannot be separated by a computable set. The diagonal predicate on numbers
is compiled by numeralwise representation of computable predicates. -/
theorem proof_refutation_inseparable (T : ArithmeticTheory) [𝗣𝗔⁻ ⪯ T]
    (cut : Set ArithmeticSentence) (computableCut : ComputablePred (· ∈ cut))
    (accept : ∀ s, T ⊢ s → s ∈ cut) (reject : ∀ s, T ⊢ ∼s → s ∉ cut) : False := by
  classical
  let read (n : ℕ) := (Encodable.decode (α := ArithmeticSentence) n).getD ⊥
  have readComp : Computable read := Computable.option_getD Computable.decode (Computable.const ⊥)
  let diagCode (n : ℕ) := Bootstrapping.Arithmetic.substNumeral n n
  have diagComp : Computable diagCode :=
    (computable₂_iff_sigma1.mpr Bootstrapping.Arithmetic.substNumeral.definable).comp
      Computable.id Computable.id
  let misses (n : ℕ) := read (diagCode n) ∉ cut
  have effective : ComputablePred misses :=
    computablePred_iff_computable_decide.mpr (computableCut.not.decide.comp (readComp.comp diagComp))
  let p := codeOfComputablePred misses
  let app (q : ArithmeticSemisentence 1) (n : ℕ) : ArithmeticSentence := q/[↑n]
  let name (q : ArithmeticSemisentence 1) : ℕ := ⌜q⌝
  have verdict (n : ℕ) : app p n ∈ cut ↔ misses n := by
    constructor
    · intro accepted
      apply Classical.byContradiction
      intro h
      exact reject _ (codeOfComputablePred_provable_neg (T := T) effective h) accepted
    · intro h
      exact accept _ (codeOfComputablePred_provable (T := T) effective h)
  have reads (q : ArithmeticSemisentence 1) : read (diagCode (name q)) = app q (name q) := by
    simp only [diagCode, name, app, Bootstrapping.Arithmetic.substNumeral_app_quote, Sentence.coe_quote]
    simp [read, Sentence.quote_eq_encode_nat, Encodable.encodek]
  obtain ⟨s, flips⟩ := diagonalFixedPoint app name (· ∈ cut) (· ∉ cut)
    ⟨p, funext fun q => propext (by simpa only [misses, reads] using verdict (name q))⟩
  exact iff_not_self (Iff.of_eq flips)

/-- Under consistency alone, completeness of an r.e. extension would make
its theorems and their complement r.e., yielding the forbidden separator. -/
theorem godel_of_consistency (T : ArithmeticTheory) [𝗣𝗔⁻ ⪯ T] [T.RE] [Consistent T] :
    Incomplete T := by
  apply not_complete_iff_incomplete.mp
  intro total
  have negComp : Computable (fun s : ArithmeticSentence => ∼s) :=
    computable_iff_sigma1_simulate (f := Bootstrapping.neg (V := ℕ) ℒₒᵣ) (by definability)
      fun s => by simp [← Sentence.quote_eq_encode_nat, Sentence.quote_def, Semiformula.quote_def]
  have disjoint (s : ArithmeticSentence) (hn : T ⊢ ∼s) (hp : T ⊢ s) : False :=
    Consistent.not_bot (𝓢 := T) (neg_mdp hn hp)
  have proofs : REPred (fun s : ArithmeticSentence => T ⊢ s) := Theory.rePred_theory
  have complement : REPred (fun s : ArithmeticSentence => T ⊬ s) :=
    (proofs.comp negComp).of_eq fun s =>
      ⟨disjoint s, fun h => (total.con s).resolve_left h⟩
  exact proof_refutation_inseparable T {s | T ⊢ s}
    (ComputablePred.computable_iff_re_compl_re'.mpr ⟨proofs, complement⟩)
    (fun _ hp => hp) disjoint

end Arithmetic

open Lean in
run_cmd
  let allowed := [``propext, ``Classical.choice, ``Quot.sound]
  for (decl, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms decl do
      unless allowed.contains dep do
        throwError "{decl} depends on {dep}"

end DDF.FrontierDiscovery.UniversalDiagonalCantorTarskiRiceGodel
