import Mathlib.ModelTheory.Syntax
import Mathlib.ModelTheory.Semantics
import Mathlib.ModelTheory.Satisfiability
import DDF.MindAndLanguage.SemanticsReferenceAndTruth

/-!
# First-order truth and the cardinality of an interpretation

The two names, the unary operation, and the three qualities form a first-order
signature. Translating into this signature preserves denotation and satisfaction
even for open formulas. Reversing the bound indices reconciles the two
conventions for extending a valuation under a quantifier.

On an infinite set, distinguish two points, let the operation exchange them,
and let the predicates pick out the two points and their complement. A finite
assignment can record equalities with the named points and with earlier
choices. A fresh element is always available on either side. This gives a
back-and-forth proof for every sentence of the signature.
-/

namespace DDF.Groundings.MathlibModelTheorySemanticsBridge

open FirstOrder
open DDF.MindAndLanguage.SemanticsReferenceAndTruth

inductive FunctionSymbol : ℕ → Type where
  | name (b : Bool) : FunctionSymbol 0
  | next : FunctionSymbol 1

inductive RelationSymbol : ℕ → Type where
  | quality (q : Quality) : RelationSymbol 1

def L : Language := ⟨FunctionSymbol, RelationSymbol⟩

/-- Interpret all symbols using the denotations and extensions of a DDF model. -/
@[instance_reducible] def asStructure {V : Type*} (m : Model V) : L.Structure V where
  funMap {n} f := match n, (f : FunctionSymbol n) with
    | _, .name b => fun _ => m.designate b
    | _, .next => fun v => m.successor (v 0)
  RelMap {n} r := match n, (r : RelationSymbol n) with
    | _, .quality q => fun v => v 0 ∈ m.extension q

def encodeTerm {n : ℕ} : Expr n → L.Term (Empty ⊕ Fin n)
  | .var i => .var (.inr i.rev)
  | .name b => .func (FunctionSymbol.name b) Fin.elim0
  | .next t => .func FunctionSymbol.next (fun _ => encodeTerm t)

def encodeFormula {n : ℕ} : Formula n → L.BoundedFormula Empty n
  | .pred q t => .rel (RelationSymbol.quality q) (fun _ => encodeTerm t)
  | .equal s t => .equal (encodeTerm s) (encodeTerm t)
  | .falsum => ⊥
  | .conj p q => encodeFormula p ⊓ encodeFormula q
  | .impl p q => .imp (encodeFormula p) (encodeFormula q)
  | .all p => .all (encodeFormula p)

variable {V : Type*} {n : ℕ}

theorem realize_encodeTerm (m : Model V) (t : Expr n) (v : Empty → V) (xs : Fin n → V) :
    letI := asStructure m
    (encodeTerm t).realize (Sum.elim v xs) = denote m (xs ∘ Fin.rev) t := by
  let _ := asStructure m
  induction t with
  | var | name => rfl
  | next t ih => exact congrArg m.successor ih

/-- Satisfaction is preserved and reflected at every binder depth. -/
theorem realize_encodeFormula (m : Model V) (p : Formula n) (v : Empty → V)
    (xs : Fin n → V) :
    letI := asStructure m
    (encodeFormula p).Realize v xs ↔ Satisfies m (xs ∘ Fin.rev) p := by
  let _ := asStructure m
  induction p with
  | pred q t =>
    change (encodeTerm t).realize (Sum.elim v xs) ∈ m.extension q ↔ _
    rw [realize_encodeTerm]
    rfl
  | equal s t =>
    change (encodeTerm s).realize (Sum.elim v xs) = (encodeTerm t).realize (Sum.elim v xs) ↔ _
    rw [realize_encodeTerm, realize_encodeTerm]
    rfl
  | falsum => rfl
  | conj p q hp hq =>
    exact Language.BoundedFormula.realize_inf.trans (and_congr (hp xs) (hq xs))
  | impl p q hp hq => exact imp_congr (hp xs) (hq xs)
  | all p ih =>
    apply forall_congr'
    intro a
    simpa only [Fin.snoc_comp_rev] using ih (Fin.snoc xs a)

theorem realize_encodeSentence (m : Model V) (p : Sentence) :
    letI := asStructure m
    V ⊨ encodeFormula p ↔ Truth m p := by
  let _ := asStructure m
  have env : (default : Fin 0 → V) ∘ Fin.rev = Fin.elim0 := funext fun i => i.elim0
  simpa only [Language.Sentence.Realize, Language.Formula.Realize, Truth, env] using
    realize_encodeFormula m p default default

/-- Natural deduction with open assumptions is sound in the induced Mathlib structure. -/
theorem realizes_of_derives {Γ : List (Formula n)} {p : Formula n} (d : Derives Γ p)
    (m : Model V) (v : Empty → V) (xs : Fin n → V) :
    letI := asStructure m
    (∀ q ∈ Γ, (encodeFormula q).Realize v xs) → (encodeFormula p).Realize v xs := by
  intro premises
  apply (realize_encodeFormula m p v xs).2
  exact derivation_sound d m _ fun q hq => (realize_encodeFormula m q v xs).1 (premises q hq)

/-! ## Infinite interpretations with two distinguished points -/

/-- The two public names denote distinct points. -/
class NamedPoints (A : Type*) where
  name : Bool ↪ A

private abbrev point (A : Type*) [NamedPoints A] (b : Bool) : A := NamedPoints.name b

noncomputable def namedModel (A : Type*) [NamedPoints A] : Model A := by
  classical
  exact {
    designate := point A
    successor := Equiv.swap (point A false) (point A true)
    extension := fun q => match q with
      | .bright => {point A true}
      | .perceptive => {point A false}
      | .ready => {x | x ≠ point A false ∧ x ≠ point A true} }

noncomputable scoped instance {A : Type*} [NamedPoints A] : L.Structure A :=
  asStructure (namedModel A)

section BackAndForth

variable {A B : Type*}

/-- The observed pairs are the graph of a partial bijection. Repetitions are harmless. -/
private def Coherent (g : List (A × B)) : Prop :=
  ∀ x ∈ g, ∀ y ∈ g, x.1 = y.1 ↔ x.2 = y.2

private theorem coherent_cons {g : List (A × B)} (hg : Coherent g) (z : A × B)
    (hz : ∀ x ∈ g, z.1 = x.1 ↔ z.2 = x.2) : Coherent (z :: g) := by
  intro x hx y hy
  rcases List.mem_cons.mp hx with h | hx'
  · subst x
    rcases List.mem_cons.mp hy with h | hy'
    · subst y
      simp
    · exact hz y hy'
  · rcases List.mem_cons.mp hy with h | hy'
    · subst y
      exact eq_comm.trans ((hz x hx').trans eq_comm)
    · exact hg x hx' y hy'

/-- An old value forces its mate. For a fresh value any point outside the finite image works. -/
private theorem match_value {ι : Type*} [Infinite B] (s : List ι) (u : ι → A) (v : ι → B)
    (h : ∀ i ∈ s, ∀ j ∈ s, u i = u j ↔ v i = v j) (a : A) :
    ∃ b : B, ∀ i ∈ s, a = u i ↔ b = v i := by
  classical
  by_cases seen : ∃ i ∈ s, a = u i
  · obtain ⟨j, hj, rfl⟩ := seen
    exact ⟨v j, h j hj⟩
  · obtain ⟨b, hb⟩ := (s.map v).toFinset.exists_notMem
    refine ⟨b, fun i hi => iff_of_false (fun he => seen ⟨i, hi, he⟩) ?_⟩
    rintro rfl
    exact hb (List.mem_toFinset.mpr (List.mem_map.mpr ⟨i, hi, rfl⟩))

private theorem extend_left [Infinite B] {g : List (A × B)} (hg : Coherent g) (a : A) :
    ∃ b : B, Coherent ((a, b) :: g) := by
  obtain ⟨b, hb⟩ := match_value g Prod.fst Prod.snd hg a
  exact ⟨b, coherent_cons hg (a, b) hb⟩

private theorem extend_right [Infinite A] {g : List (A × B)} (hg : Coherent g) (b : B) :
    ∃ a : A, Coherent ((a, b) :: g) := by
  obtain ⟨a, ha⟩ := match_value g Prod.snd Prod.fst (fun i hi j hj => (hg i hi j hj).symm) b
  exact ⟨a, coherent_cons hg (a, b) fun i hi => (ha i hi).symm⟩

private theorem snoc_mem {g : List (A × B)} {xs : Fin n → A} {ys : Fin n → B}
    (vars : ∀ i, (xs i, ys i) ∈ g) (a : A) (b : B) (i : Fin (n + 1)) :
    (Fin.snoc (α := fun _ => A) xs a i, Fin.snoc (α := fun _ => B) ys b i) ∈ (a, b) :: g := by
  refine Fin.lastCases ?_ (fun j => ?_) i
  · simp
  · simpa only [Fin.snoc_castSucc] using List.mem_cons_of_mem (a, b) (vars j)

private theorem env_mem {g : List (A × B)} {xs : Fin n → A} {ys : Fin n → B}
    (vars : ∀ i, (xs i, ys i) ∈ g) (i : Empty ⊕ Fin n) :
    (Sum.elim default xs i, Sum.elim default ys i) ∈ g := by
  cases i with
  | inl e => exact e.elim
  | inr j => exact vars j

variable [NamedPoints A] [NamedPoints B]

private def NamesPaired (g : List (A × B)) : Prop :=
  ∀ b, (point A b, point B b) ∈ g

private theorem successor_mem {g : List (A × B)} (hg : Coherent g) (names : NamesPaired g)
    {a : A} {b : B} (h : (a, b) ∈ g) :
    ((namedModel A).successor a, (namedModel B).successor b) ∈ g := by
  classical
  have atName (i : Bool) : a = point A i ↔ b = point B i := hg _ h _ (names i)
  by_cases h₀ : a = point A false
  · simpa [namedModel, Equiv.swap_apply_def, h₀, (atName false).1 h₀] using names true
  by_cases h₁ : a = point A true
  · simpa [namedModel, Equiv.swap_apply_def, h₁, (atName true).1 h₁] using names false
  simpa [namedModel, Equiv.swap_apply_def, h₀, h₁, (atName false).not.mp h₀,
    (atName true).not.mp h₁] using h

private theorem quality_iff {g : List (A × B)} (hg : Coherent g) (names : NamesPaired g)
    {a : A} {b : B} (h : (a, b) ∈ g) (q : Quality) :
    a ∈ (namedModel A).extension q ↔ b ∈ (namedModel B).extension q := by
  have atName (i : Bool) : a = point A i ↔ b = point B i := hg _ h _ (names i)
  cases q with
  | bright => exact atName true
  | perceptive => exact atName false
  | ready => exact and_congr (atName false).not (atName true).not

private theorem term_mem {ι : Type*} {g : List (A × B)} (hg : Coherent g)
    (names : NamesPaired g) {u : ι → A} {v : ι → B} (vars : ∀ i, (u i, v i) ∈ g)
    (t : L.Term ι) : (t.realize u, t.realize v) ∈ g := by
  induction t with
  | var i => exact vars i
  | func f ts ih =>
    cases f with
    | name b => exact names b
    | next => exact successor_mem hg names (ih 0)

/-- Finite partial bijections containing the two names preserve all bounded formulas. -/
private theorem bounded_agreement [Infinite A] [Infinite B] (p : L.BoundedFormula Empty n)
    (g : List (A × B)) (hg : Coherent g) (names : NamesPaired g)
    (xs : Fin n → A) (ys : Fin n → B) (vars : ∀ i, (xs i, ys i) ∈ g) :
    p.Realize default xs ↔ p.Realize default ys := by
  induction p generalizing g with
  | falsum => rfl
  | equal s t =>
    exact hg _ (term_mem hg names (env_mem vars) s) _ (term_mem hg names (env_mem vars) t)
  | rel r ts =>
    cases r with
    | quality q =>
      exact quality_iff hg names (term_mem hg names (env_mem vars) (ts 0)) q
  | imp p q hp hq =>
    exact imp_congr (hp g hg names xs ys vars) (hq g hg names xs ys vars)
  | all p ih =>
    constructor
    · intro hall b
      obtain ⟨a, hab⟩ := extend_right hg b
      have keep : NamesPaired ((a, b) :: g) := fun i => List.mem_cons_of_mem _ (names i)
      exact (ih _ hab keep _ _ (snoc_mem vars a b)).1 (hall a)
    · intro hall a
      obtain ⟨b, hab⟩ := extend_left hg a
      have keep : NamesPaired ((a, b) :: g) := fun i => List.mem_cons_of_mem _ (names i)
      exact (ih _ hab keep _ _ (snoc_mem vars a b)).2 (hall b)

/-- Every pair of infinite interpretations in this family is elementarily equivalent. -/
theorem named_elementarilyEquivalent [Infinite A] [Infinite B] : A ≅[L] B := by
  let g : List (A × B) := [false, true].map fun b => (point A b, point B b)
  have names : NamesPaired g := by
    intro b
    exact List.mem_map.mpr ⟨b, by cases b <;> simp, rfl⟩
  have hg : Coherent g := by
    intro x hx y hy
    obtain ⟨i, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨j, _, rfl⟩ := List.mem_map.mp hy
    exact NamedPoints.name.injective.eq_iff.trans NamedPoints.name.injective.eq_iff.symm
  apply Language.elementarilyEquivalent_iff.mpr
  intro p
  exact bounded_agreement p g hg names default default (fun i => i.elim0)

end BackAndForth

/-! ## A complete theory at two different cardinalities -/

abbrev M₁ := ℕ
abbrev M₂ := Set ℕ

scoped instance : NamedPoints M₁ where
  name := ⟨fun b => if b then 1 else 0, by decide⟩

scoped instance : NamedPoints M₂ where
  name := ⟨fun b => {point M₁ b}, Set.singleton_injective.comp NamedPoints.name.injective⟩

noncomputable def T : L.Theory := L.completeTheory M₁

/-- The named object is bright, and an unnamed object satisfies the third predicate. -/
def observation : L.Sentence := encodeFormula
  (.conj assertion (.impl (.all (.impl (.pred .ready (.var 0)) .falsum)) .falsum))

theorem observation_mem : observation ∈ T := by
  apply Language.mem_completeTheory.mpr
  apply (realize_encodeSentence (namedModel M₁) _).2
  constructor
  · rfl
  · intro noneReady
    apply noneReady 2
    change (2 : ℕ) ≠ 0 ∧ (2 : ℕ) ≠ 1
    decide

/-- No finite list of translated premises true in the theory derives falsity in DDF. -/
theorem no_derivation_of_falsum {Γ : List Sentence}
    (premises : ∀ p ∈ Γ, encodeFormula p ∈ T) : ¬ Derives Γ .falsum := by
  intro d
  apply derivation_sound d (namedModel M₁) Fin.elim0
  intro p hp
  exact (realize_encodeSentence (namedModel M₁) p).1
    (Language.mem_completeTheory.mp (premises p hp))

theorem model_cardinal_lt : Cardinal.mk M₁ < Cardinal.mk M₂ := by
  rw [Cardinal.mk_set]
  exact Cardinal.cantor _

/-- Both official models realize the entire complete theory. Their carriers have
different cardinalities, so there can be no first-order isomorphism between them. -/
theorem complete_theory_distinct_models :
    T.IsComplete ∧ M₁ ⊨ T ∧ M₂ ⊨ T ∧ (M₁ ≅[L] M₂) ∧ ¬ Nonempty (M₁ ≃[L] M₂) := by
  have agree : M₁ ≅[L] M₂ := named_elementarilyEquivalent
  have first : M₁ ⊨ T := Language.model_completeTheory
  refine ⟨Language.completeTheory.isComplete L M₁, first,
    agree.theory_model_iff.mp first, agree, ?_⟩
  rintro ⟨e⟩
  exact model_cardinal_lt.ne (Cardinal.mk_congr e.toEquiv)

/-- Even the full truth set of DDF sentences agrees across these two cardinalities. -/
theorem same_ddf_truth_set :
    {p : Sentence | Truth (namedModel M₁) p} = {p | Truth (namedModel M₂) p} := by
  ext p
  have agree : M₁ ≅[L] M₂ := named_elementarilyEquivalent
  exact (realize_encodeSentence (namedModel M₁) p).symm.trans
    ((agree.realize_sentence (encodeFormula p)).trans (realize_encodeSentence (namedModel M₂) p))

/-- Even a readout given both complete sentence truth sets cannot recover
the cardinality of every infinite interpretation in this family. -/
theorem no_cardinality_from_sentence_truth :
    ¬ ∃ recover : L.Theory × Set Sentence → Cardinal.{0},
      ∀ (A : Type) [NamedPoints A] [Infinite A],
        recover (L.completeTheory A, {p | Truth (namedModel A) p}) = Cardinal.mk A := by
  rintro ⟨recover, correct⟩
  have agree : M₁ ≅[L] M₂ := named_elementarilyEquivalent
  apply model_cardinal_lt.ne
  rw [← correct M₁, ← correct M₂, agree.completeTheory_eq, same_ddf_truth_set]

/-! ## Finite-vs-Infinite Algebraic Law Separation (Equational Theories Lesson) -/

/-- Structural law separating every finite domain from infinite domains
(distilling the finite-vs-infinite separation mapped at scale by Terence Tao's
2025-2026 Equational Theories Project, `arXiv:2512.07087`):
1. On EVERY finite carrier `α` (`Fintype α`), every injective endomorphism
   `f : α → α` is automatically surjective (by finite pigeonhole).
2. On the infinite carrier `ℕ`, the successor map `Nat.succ` is strictly
   injective yet fails to be surjective (`0` is never in its range).
Consequently, testing a universal structural implication on every finite model
cannot establish that it holds across infinite-horizon systems. -/
theorem finite_injective_surjective_vs_infinite_countermodel :
    (∀ (α : Type) [Fintype α] (f : α → α), Function.Injective f → Function.Surjective f) ∧
    (∃ f : ℕ → ℕ, Function.Injective f ∧ ¬ Function.Surjective f) := by
  refine ⟨fun α _ f hf => Finite.injective_iff_surjective.mp hf,
    ⟨Nat.succ, Nat.succ_injective, fun hsurj => ?_⟩⟩
  obtain ⟨n, hn⟩ := hsurj 0
  exact Nat.succ_ne_zero n hn

end DDF.Groundings.MathlibModelTheorySemanticsBridge
