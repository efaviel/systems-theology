import Mathlib.Data.Fintype.Basic

/-!
# Typed composition, quantifier scope, and epistemic opacity

An individual concept picks an entity at each world. A proposition picks a truth
value at each world. Functional types act on these meanings, so a lexical operator
can evaluate its complement at another world. Quantifiers range over the entities
of a constant domain. Each bound entity keeps its value across worlds.
-/

namespace DDF.DeepReality.MontagueCompositionalLinguistics

universe u

inductive Ty where
  | e
  | t
  | arr (domain codomain : Ty)
  deriving DecidableEq

local infixr:60 " ⇒ " => Ty.arr

abbrev PredTy := Ty.e ⇒ Ty.t
abbrev QuantTy := PredTy ⇒ Ty.t

def Value (W E : Type u) : Ty → Type u
  | .e => W → E
  | .t => W → Prop
  | .arr a b => Value W E a → Value W E b

inductive Determiner where
  | every | some
  deriving DecidableEq

inductive Noun where
  | person | astronomer
  deriving DecidableEq

inductive TransitiveVerb where
  | loves | observes
  deriving DecidableEq

inductive Name where
  | morningStar | eveningStar
  deriving DecidableEq

structure Model (W E : Type u) where
  refer : Name → W → E
  noun : Noun → W → E → Prop
  verb : TransitiveVerb → W → E → E → Prop
  visible : W → E → Prop
  accessible : W → W → Prop

inductive Lex : Ty → Type where
  | name (n : Name) : Lex .e
  | noun (n : Noun) : Lex PredTy
  | verb (v : TransitiveVerb) : Lex (.e ⇒ PredTy)
  | det (d : Determiner) : Lex (PredTy ⇒ QuantTy)
  | visible : Lex PredTy
  | neg : Lex (.t ⇒ .t)
  | knows : Lex (.t ⇒ .t)
  | possibly : Lex (.t ⇒ .t)

variable {W E : Type u}

def rigid (x : E) : W → E := fun _ => x

def predication (P : W → E → Prop) (x : W → E) (w : W) : Prop := P w (x w)

def knowledge (M : Model W E) (p : W → Prop) (w : W) : Prop :=
  ∀ v, M.accessible w v → p v

/-- A transitive verb takes its object first. The model relation is in subject,
object order. Both arguments are evaluated at the world of predication. -/
def Lex.meaning {a : Ty} (M : Model W E) : Lex a → Value W E a
  | .name n => M.refer n
  | .noun n => predication (M.noun n)
  | .verb v => fun obj subj w => M.verb v w (subj w) (obj w)
  | .det .every => fun restr body w => ∀ x, restr (rigid x) w → body (rigid x) w
  | .det .some => fun restr body w => ∃ x, restr (rigid x) w ∧ body (rigid x) w
  | .visible => predication M.visible
  | .neg => fun p w => ¬ p w
  | .knows => knowledge M
  | .possibly => fun p w => ∃ v, M.accessible w v ∧ p v

/-! ## Typed lambda terms and substitution -/

inductive Var : List Ty → Ty → Type where
  | here {Γ : List Ty} {a : Ty} : Var (a :: Γ) a
  | there {Γ : List Ty} {a b : Ty} : Var Γ a → Var (b :: Γ) a

inductive Term : List Ty → Ty → Type where
  | var {Γ : List Ty} {a : Ty} : Var Γ a → Term Γ a
  | lex {Γ : List Ty} {a : Ty} : Lex a → Term Γ a
  | app {Γ : List Ty} {a b : Ty} : Term Γ (.arr a b) → Term Γ a → Term Γ b
  | lam {Γ : List Ty} {a b : Ty} : Term (a :: Γ) b → Term Γ (.arr a b)

variable {Γ Δ : List Ty} {a b : Ty}

abbrev Env (W E : Type u) (Γ : List Ty) := ∀ {c}, Var Γ c → Value W E c

def Env.empty : Env W E [] := fun {_} i => nomatch i

def Env.extend (ρ : Env W E Γ) (x : Value W E a) : Env W E (a :: Γ)
  | _, .here => x
  | _, .there i => ρ i

def Term.denote (M : Model W E) :
    {Γ : List Ty} → {a : Ty} → Env W E Γ → Term Γ a → Value W E a
  | _, _, ρ, .var i => ρ i
  | _, _, _, .lex l => l.meaning M
  | _, _, ρ, .app f s => f.denote M ρ (s.denote M ρ)
  | _, _, ρ, .lam body => fun x => body.denote M (Env.extend ρ x)

def Term.eval (M : Model W E) (s : Term [] a) : Value W E a :=
  s.denote M Env.empty

abbrev Renaming (Γ Δ : List Ty) := ∀ {c}, Var Γ c → Var Δ c
abbrev Substitution (Γ Δ : List Ty) := ∀ {c}, Var Γ c → Term Δ c

def Renaming.lift (r : Renaming Γ Δ) : Renaming (a :: Γ) (a :: Δ)
  | _, .here => .here
  | _, .there i => .there (r i)

def Term.rename : {Γ Δ : List Ty} → {a : Ty} → Renaming Γ Δ → Term Γ a → Term Δ a
  | _, _, _, r, .var i => .var (r i)
  | _, _, _, _, .lex l => .lex l
  | _, _, _, r, .app f s => .app (f.rename r) (s.rename r)
  | _, _, _, r, .lam body => .lam (body.rename (Renaming.lift r))

theorem denote_rename (M : Model W E) (s : Term Γ a) (r : Renaming Γ Δ)
    (ρ : Env W E Γ) (δ : Env W E Δ) (h : ∀ {c} (i : Var Γ c), δ (r i) = ρ i) :
    (s.rename r).denote M δ = s.denote M ρ := by
  induction s generalizing Δ with
  | var i => exact h i
  | lex => rfl
  | app f s ihf ihs =>
    exact congrFun (ihf r ρ δ h) _ |>.trans (congrArg _ (ihs r ρ δ h))
  | lam body ih =>
    funext x
    apply ih (Renaming.lift r) (Env.extend ρ x) (Env.extend δ x)
    intro c i
    cases i with
    | here => rfl
    | there j => exact h j

/-- Crossing a binder preserves its new variable and shifts each replacement
past that variable. This prevents a free variable from becoming bound. -/
def Substitution.lift (σ : Substitution Γ Δ) : Substitution (a :: Γ) (a :: Δ)
  | _, .here => .var .here
  | _, .there i => (σ i).rename Var.there

def Term.subst : {Γ Δ : List Ty} → {a : Ty} → Substitution Γ Δ → Term Γ a → Term Δ a
  | _, _, _, σ, .var i => σ i
  | _, _, _, _, .lex l => .lex l
  | _, _, _, σ, .app f s => .app (f.subst σ) (s.subst σ)
  | _, _, _, σ, .lam body => .lam (body.subst (Substitution.lift σ))

theorem denote_subst (M : Model W E) (s : Term Γ a) (σ : Substitution Γ Δ)
    (ρ : Env W E Γ) (δ : Env W E Δ)
    (h : ∀ {c} (i : Var Γ c), (σ i).denote M δ = ρ i) :
    (s.subst σ).denote M δ = s.denote M ρ := by
  induction s generalizing Δ with
  | var i => exact h i
  | lex => rfl
  | app f s ihf ihs =>
    exact congrFun (ihf σ ρ δ h) _ |>.trans (congrArg _ (ihs σ ρ δ h))
  | lam body ih =>
    funext x
    apply ih (Substitution.lift σ) (Env.extend ρ x) (Env.extend δ x)
    intro c i
    cases i with
    | here => rfl
    | there j =>
      exact (denote_rename M (σ j) Var.there δ (Env.extend δ x) (fun _ => rfl)).trans (h j)

def Substitution.single (s : Term Γ a) : Substitution (a :: Γ) Γ
  | _, .here => s
  | _, .there i => .var i

theorem beta_sound (M : Model W E) (ρ : Env W E Γ) (body : Term (a :: Γ) b)
    (s : Term Γ a) :
    (Term.app (.lam body) s).denote M ρ = (body.subst (Substitution.single s)).denote M ρ := by
  symm
  apply denote_subst M body (Substitution.single s) (Env.extend ρ (s.denote M ρ)) ρ
  intro c i
  cases i <;> rfl

/-! ## Surface clauses and their scope derivations -/

structure NounPhrase where
  determiner : Determiner
  noun : Noun

def NounPhrase.term (np : NounPhrase) : Term Γ QuantTy :=
  .app (.lex (.det np.determiner)) (.lex (.noun np.noun))

def NounPhrase.words (np : NounPhrase) : List String :=
  let d := match np.determiner with
    | .every => "every"
    | .some => "some"
  let n := match np.noun with
    | .person => "person"
    | .astronomer => "astronomer"
  [d, n]

structure Clause where
  subject : NounPhrase
  verb : TransitiveVerb
  object : NounPhrase

def Clause.words (c : Clause) : List String :=
  let v := match c.verb with
    | .loves => "loves"
    | .observes => "observes"
  c.subject.words ++ [v] ++ c.object.words

inductive Scope where
  | subjectWide | objectWide

structure Reading where
  clause : Clause
  scope : Scope

def Reading.words (r : Reading) := r.clause.words

def verbPhrase (v : TransitiveVerb) (subj obj : Term Γ .e) : Term Γ .t :=
  .app (.app (.lex (.verb v)) obj) subj

/-- The outer phrase takes scope over the inner phrase. Grammatical roles
stay fixed when the order of the two binders changes. -/
def Reading.term (r : Reading) : Term [] .t :=
  let c := r.clause
  match r.scope with
  | .subjectWide =>
    .app c.subject.term (.lam (.app c.object.term (.lam
      (verbPhrase c.verb (.var (.there .here)) (.var .here)))))
  | .objectWide =>
    .app c.object.term (.lam (.app c.subject.term (.lam
      (verbPhrase c.verb (.var .here) (.var (.there .here))))))

def everySome (s : Noun) (v : TransitiveVerb) (o : Noun) : Clause :=
  ⟨⟨.every, s⟩, v, ⟨.some, o⟩⟩

theorem subjectWide_truth (M : Model W E) (s : Noun) (v : TransitiveVerb) (o : Noun) (w : W) :
    (Reading.mk (everySome s v o) .subjectWide).term.eval M w ↔
      ∀ x, M.noun s w x → ∃ y, M.noun o w y ∧ M.verb v w x y := Iff.rfl

theorem objectWide_truth (M : Model W E) (s : Noun) (v : TransitiveVerb) (o : Noun) (w : W) :
    (Reading.mk (everySome s v o) .objectWide).term.eval M w ↔
      ∃ y, M.noun o w y ∧ ∀ x, M.noun s w x → M.verb v w x y := Iff.rfl

theorem objectWide_entails_subjectWide (M : Model W E) (s : Noun) (v : TransitiveVerb)
    (o : Noun) (w : W) :
    (Reading.mk (everySome s v o) .objectWide).term.eval M w →
      (Reading.mk (everySome s v o) .subjectWide).term.eval M w := by
  rw [objectWide_truth, subjectWide_truth]
  rintro ⟨y, hy, common⟩ x hx
  exact ⟨y, hy, common x hx⟩

namespace ScopeExample

inductive Person where
  | ada | ben
  deriving DecidableEq

instance : Fintype Person := ⟨{.ada, .ben}, by intro x; cases x <;> simp⟩

/-- One world, two people, and the identity relation as the extension of love. -/
def model : Model Unit Person where
  refer := fun _ _ => .ada
  noun n _ _ := n = .person
  verb v _ x y := v = .loves ∧ x = y
  visible := fun _ _ => True
  accessible := fun _ _ => True

def surfaceReading : Reading := ⟨everySome .person .loves .person, .subjectWide⟩
def inverseReading : Reading := ⟨everySome .person .loves .person, .objectWide⟩

theorem surface_true : surfaceReading.term.eval model () := by
  apply (subjectWide_truth model .person .loves .person ()).2
  exact fun x _ => ⟨x, rfl, rfl, rfl⟩

theorem inverse_false : ¬ inverseReading.term.eval model () := by
  intro h
  obtain ⟨y, _, common⟩ := (objectWide_truth model .person .loves .person ()).1 h
  have ha : Person.ada = y := (common .ada rfl).2
  have hb : Person.ben = y := (common .ben rfl).2
  exact Person.noConfusion (ha.trans hb.symm)

theorem quantifier_scope_ambiguity :
    surfaceReading.words = ["every", "person", "loves", "some", "person"] ∧
    surfaceReading.words = inverseReading.words ∧
    surfaceReading.term.eval model () ∧ ¬ inverseReading.term.eval model () :=
  ⟨rfl, rfl, surface_true, inverse_false⟩

/-- A single truth assignment to surface strings cannot agree with both derivations. -/
theorem no_surface_truth_assignment :
    ¬ ∃ truth : List String → Prop, ∀ r : Reading, truth r.words = r.term.eval model () := by
  rintro ⟨truth, agrees⟩
  have h : truth surfaceReading.words := (agrees surfaceReading).symm ▸ surface_true
  exact inverse_false ((agrees inverseReading) ▸ h)

end ScopeExample

/-! ## Co-reference and epistemic substitution -/

theorem extensional_substitution (P : W → E → Prop) (f g : W → E) (w : W)
    (h : f w = g w) : predication P f w ↔ predication P g w := by
  unfold predication
  rw [h]

/-- Every world-indexed property gives the same knowledge report exactly when
the concepts agree at all accessible worlds. The converse tests the property
of being the entity picked out by the first concept at the evaluation world. -/
theorem knowledge_substitution_iff (M : Model W E) (f g : W → E) (w : W) :
    (∀ P : W → E → Prop, knowledge M (predication P f) w ↔ knowledge M (predication P g) w) ↔
      ∀ v, M.accessible w v → f v = g v := by
  constructor
  · intro respects
    exact (respects (fun v x => f v = x)).1 (fun _ _ => rfl)
  · intro agree P
    constructor
    · intro hf v hv
      exact (extensional_substitution P f g v (agree v hv)).1 (hf v hv)
    · intro hg v hv
      exact (extensional_substitution P f g v (agree v hv)).2 (hg v hv)

/-- Equality of individual concepts permits replacement even in a typed
context with nested binders and modal operators. -/
theorem substitution_of_equal_intensions (M : Model W E) (f g : Term [] .e)
    (h : ∀ w, f.eval M w = g.eval M w) (body : Term [.e] a) :
    (body.subst (Substitution.single f)).eval M = (body.subst (Substitution.single g)).eval M := by
  change (body.subst _).denote M Env.empty = (body.subst _).denote M Env.empty
  rw [← beta_sound, ← beta_sound]
  exact congrArg ((Term.lam body).eval M) (funext h)

def appearsVisible (n : Name) : Term [] .t := .app (.lex .visible) (.lex (.name n))
def knowsVisible (n : Name) : Term [] .t := .app (.lex .knows) (appearsVisible n)

namespace StarExample

inductive Sky where
  | actual | alternative
  deriving DecidableEq

instance : Fintype Sky := ⟨{.actual, .alternative}, by intro x; cases x <;> simp⟩

inductive Body where
  | venus | mercury
  deriving DecidableEq

instance : Fintype Body := ⟨{.venus, .mercury}, by intro x; cases x <;> simp⟩

/-- Both descriptions designate Venus in the actual sky. In an alternative
the observer considers possible, the evening description designates Mercury.
The accessibility relation includes the actual sky at each evaluation point. -/
def model : Model Sky Body where
  refer
    | .eveningStar, .alternative => .mercury
    | _, _ => .venus
  noun := fun _ _ _ => False
  verb := fun _ _ _ _ => False
  visible := fun _ x => x = .venus
  accessible := fun _ _ => True

theorem actual_coreference :
    model.refer .morningStar .actual = model.refer .eveningStar .actual := rfl

theorem actual_predicates_agree (P : Sky → Body → Prop) :
    predication P (model.refer .morningStar) .actual ↔
      predication P (model.refer .eveningStar) .actual :=
  extensional_substitution _ _ _ _ actual_coreference

theorem morning_known : (knowsVisible .morningStar).eval model .actual := by
  intro v _
  cases v <;> rfl

theorem evening_not_known : ¬ (knowsVisible .eveningStar).eval model .actual := by
  intro knows
  have impossible : Body.mercury = Body.venus := knows .alternative trivial
  cases impossible

/-- The observer knows that the morning star is visible and considers it
possible that the evening star is invisible. Both are visible in the actual sky. -/
theorem frege_opacity :
    model.refer .morningStar .actual = model.refer .eveningStar .actual ∧
    (appearsVisible .morningStar).eval model .actual ∧
    (appearsVisible .eveningStar).eval model .actual ∧
    (knowsVisible .morningStar).eval model .actual ∧
    ¬ (knowsVisible .eveningStar).eval model .actual ∧
    (Term.app (.lex .possibly) (.app (.lex .neg) (appearsVisible .eveningStar))).eval
      model .actual := by
  refine ⟨actual_coreference, rfl, rfl, morning_known, evening_not_known, .alternative, trivial, ?_⟩
  intro eqn
  exact Body.noConfusion eqn

end StarExample

end DDF.DeepReality.MontagueCompositionalLinguistics
