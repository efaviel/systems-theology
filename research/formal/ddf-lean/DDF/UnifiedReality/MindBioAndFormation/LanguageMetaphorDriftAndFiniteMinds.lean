import Mathlib.Data.Multiset.Sort
import Mathlib.Data.String.Basic
import Mathlib.Logic.Equiv.List
import DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal
import DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality
import Lean.Util.CollectAxioms

/-!
# Language, structural metaphor, and finite minds

Five mathematical results concern what survives a change of representation.
Their witnesses use a directed cycle, a two-epoch lexicon, a square in two
coordinate systems, finite arithmetic programs, and ordered expression trees.
-/

namespace DDF.UnifiedReality.MindBioAndFormation.LanguageMetaphorDriftAndFiniteMinds

open Function (Surjective)
open DDF.Foundations.ModalAndOntology (no_functional_of_fiber_separation)

universe u v w z

/-! ## Structural metaphor -/

/-- The type parameter is the carrier of the relational structure. -/
structure RelStruct (α : Type*) where
  R : α → α → Prop

structure PartialRelHom {α β : Type*} (S : RelStruct α) (T : RelStruct β) where
  map : α → Option β
  preserves : ∀ {x y a b}, map x = some a → map y = some b → S.R x y → T.R a b

/-- A proposed unary projection has a counterexample on the defined graph. -/
def UnlicensedProjection {α β : Type*} {S : RelStruct α} {T : RelStruct β}
    (h : PartialRelHom S T) (P : α → Prop) (Q : β → Prop) : Prop :=
  ∃ x y, h.map x = some y ∧ P x ∧ ¬ Q y

/-- Even a homomorphism defined everywhere on its source can omit a target. -/
def TransferCeiling {α β : Type*} (S : RelStruct α) (T : RelStruct β) : Prop :=
  (¬ ∃ f : α → β, Surjective f) ∧ IsEmpty (S.R ≃r T.R) ∧
    ∀ h : PartialRelHom S T, ∃ y, ∀ x, h.map x ≠ some y

private theorem transferCeiling_of_no_embedding {α β : Type*} (S : RelStruct α) (T : RelStruct β)
    (noEmbedding : ¬ Nonempty (β ↪ α)) : TransferCeiling S T := by
  classical
  have omission (f : α → Option β) : ∃ y, ∀ x, f x ≠ some y := by
    by_contra! covers
    choose preimage hits using covers
    apply noEmbedding
    exact ⟨⟨preimage, fun x y h =>
      Option.some.inj ((hits x).symm.trans ((congrArg f h).trans (hits y)))⟩⟩
  refine ⟨?_, ⟨fun e => noEmbedding ⟨e.toEquiv.symm.toEmbedding⟩⟩, fun h => omission h.map⟩
  rintro ⟨f, onto⟩
  obtain ⟨y, missed⟩ := omission (some ∘ f)
  obtain ⟨x, rfl⟩ := onto y
  exact missed x rfl

/-- A terminal point has no outgoing edge to a different point. -/
def hasBoundary {α : Type*} (S : RelStruct α) (x : α) : Prop :=
  ∀ y, S.R x y → y = x

def twoPointPath : RelStruct (Fin 2) := ⟨(· ≤ ·)⟩

def threePointCycle : RelStruct (Fin 3) := ⟨fun x y => x = y ∨ y = x + 1⟩

/-- Include the initial point to transfer the whole path, or retain only its tip. -/
def pathMetaphor (includeStart : Bool) : PartialRelHom twoPointPath threePointCycle where
  map x := if includeStart = true ∨ x = 1 then some x.castSucc else none
  preserves := by
    intro x y a b ha hb edge
    split at ha <;> simp_all only [Option.some.injEq, reduceCtorEq]
    split at hb <;> simp_all only [Option.some.injEq, reduceCtorEq]
    subst a
    subst b
    have embeds : ∀ i j : Fin 2, i ≤ j → i.castSucc = j.castSucc ∨ j.castSucc = i.castSucc + 1 :=
      by decide
    exact embeds x y edge

/-- Both maps transfer a real edge. The full map transfers a directed edge
between distinct points. The restricted map retains the loop at the tip,
where projecting terminality would make a false assertion about the cycle. -/
def PathMetaphorWitness : Prop :=
  (∀ x, (pathMetaphor true).map x = some x.castSucc) ∧
  twoPointPath.R 0 1 ∧ threePointCycle.R 0 1 ∧
  (∀ x, (pathMetaphor true).map x ≠ some 2) ∧
  (pathMetaphor false).map 0 = none ∧ (pathMetaphor false).map 1 = some 1 ∧
  twoPointPath.R 1 1 ∧ threePointCycle.R 1 1 ∧
  UnlicensedProjection (pathMetaphor false) (hasBoundary twoPointPath) (hasBoundary threePointCycle) ∧
  ∀ y, ¬ hasBoundary threePointCycle y

private theorem pathMetaphor_witness : PathMetaphorWitness := by
  have terminal : hasBoundary twoPointPath 1 := by
    intro y hy
    exact le_antisymm (Fin.le_last y) hy
  have noTerminal (y : Fin 3) : ¬ hasBoundary threePointCycle y := by
    intro h
    have stuck := h (y + 1) (Or.inr rfl)
    fin_cases y <;> contradiction
  have start : (pathMetaphor true).map 0 = some 0 := rfl
  have tip : (pathMetaphor true).map 1 = some 1 := rfl
  have retained : (pathMetaphor false).map 1 = some 1 := rfl
  have edge : twoPointPath.R 0 1 := (by decide : (0 : Fin 2) ≤ 1)
  have loop : twoPointPath.R 1 1 := le_rfl
  exact ⟨fun _ => rfl, edge, (pathMetaphor true).preserves start tip edge,
    by decide, rfl, retained, loop, (pathMetaphor false).preserves retained retained loop,
    ⟨1, 1, retained, terminal, noTerminal 1⟩, noTerminal⟩

/-- Licensed relational transfer (via affirmativa) coexists with an omitted
target and an explicitly refuted unary projection (via negativa). -/
theorem structural_metaphor_apophatic_necessity :
    (∀ {α : Type u} {β : Type v} [Fintype α] [Fintype β] (S : RelStruct α) (T : RelStruct β),
      Fintype.card α < Fintype.card β → TransferCeiling S T) ∧
    (∀ {α : Type u} {β : Type v} [Finite α] [Infinite β] (S : RelStruct α) (T : RelStruct β),
      TransferCeiling S T) ∧
    (∀ {α : Type u} {β : Type v} {S : RelStruct α} {T : RelStruct β} (h : PartialRelHom S T)
      (P : α → Prop) (Q : β → Prop), UnlicensedProjection h P Q ↔
        ¬ ∀ x y, h.map x = some y → P x → Q y) ∧
    PathMetaphorWitness := by
  refine ⟨?_, ?_, ?_, pathMetaphor_witness⟩
  · intro α β _ _ S T gap
    exact transferCeiling_of_no_embedding S T fun ⟨e⟩ =>
      gap.not_ge (Fintype.card_le_of_injective e e.injective)
  · intro α β _ _ S T
    exact transferCeiling_of_no_embedding S T fun ⟨e⟩ =>
      (Finite.of_injective e e.injective).false
  · intros
    classical
    simp only [UnlicensedProjection, not_forall, exists_prop]

/-! ## Inheritance across a change of vocabulary -/

abbrev Lexicon (V M : Type*) := ℕ → V → M

@[ext] structure Meaning (R C : Type*) where
  referent : R
  content : C

/-- A received statement carries the identity of its issuing authority. -/
@[ext] structure AttributedContent (A C : Type*) where
  authority : A
  statement : C

structure Inheritance {R A C : Type*} (old new : Meaning R (AttributedContent A C)) : Prop where
  SameReferent : new.referent = old.referent
  RealAuthority : new.content.authority = old.content.authority
  IntactContent : new.content.statement = old.content.statement

private theorem inheritance_iff {R A C : Type*} (old new : Meaning R (AttributedContent A C)) :
    Inheritance old new ↔ new = old :=
  ⟨fun h => Meaning.ext h.SameReferent (AttributedContent.ext h.RealAuthority h.IntactContent),
    fun h => h ▸ ⟨rfl, rfl, rfl⟩⟩

def PreservesInheritance {V R A C : Type*}
    (I : Lexicon V (Meaning R (AttributedContent A C))) (τ : ℕ → V → V) : Prop :=
  ∀ t v, Inheritance (I 0 v) (I t (τ t v))

private theorem paraphrase_iff {V R A C : Type*}
    (I : Lexicon V (Meaning R (AttributedContent A C))) (τ : ℕ → V → V) :
    PreservesInheritance I τ ↔ ∀ t v, I t (τ t v) = I 0 v :=
  forall_congr' fun _ => forall_congr' fun _ => inheritance_iff ..

/-- Epoch zero uses the original wording. Every later epoch uses the exchanged vocabulary. -/
def epochWording : ℕ → Bool → Bool
  | 0, v => v
  | _ + 1, v => !v

def twoEpochLexicon : Lexicon Bool (Meaning Bool (AttributedContent Bool ℕ)) :=
  fun t v =>
    let r := epochWording t v
    ⟨r, ⟨!r, r.toNat + 2⟩⟩

/-- The two words have stipulated meanings at each epoch. Historical motivation
comes from [Hamilton et al. (2016)](https://aclanthology.org/P16-1141/) and the
Tang Chinese manuscript [Pelliot chinois 3847](https://heritage.bnf.fr/france-chine/manuscrits-dunhuang). -/
theorem diachronic_drift_paraphrase_beats_frozen_repetition :
    (∀ {V : Type u} {R : Type v} {C : Type w} (I : Lexicon V (Meaning R C)) (t : ℕ) (v : V),
      (¬ ((I t v).referent = (I 0 v).referent ∧ (I t v).content = (I 0 v).content)) ↔
        I t v ≠ I 0 v) ∧
    (∀ {V : Type u} {R : Type v} {A : Type w} {C : Type z}
      (I : Lexicon V (Meaning R (AttributedContent A C))) (τ : ℕ → V → V),
      PreservesInheritance I τ ↔ ∀ t v, I t (τ t v) = I 0 v) ∧
    (∀ {V : Type u} {R : Type v} {A : Type w} {C : Type z}
      (I : Lexicon V (Meaning R (AttributedContent A C))),
      (∃ τ, PreservesInheritance I τ) ↔ ∀ t, Set.range (I 0) ⊆ Set.range (I t)) ∧
    twoEpochLexicon 1 false ≠ twoEpochLexicon 0 false ∧
    (twoEpochLexicon 1 false).referent ≠ (twoEpochLexicon 0 false).referent ∧
    epochWording 1 false = true ∧ epochWording 1 false ≠ false ∧
    twoEpochLexicon 1 true = twoEpochLexicon 0 false ∧
    PreservesInheritance twoEpochLexicon epochWording := by
  have drift : (twoEpochLexicon 1 false).referent ≠ (twoEpochLexicon 0 false).referent := by decide
  refine ⟨?_, fun I τ => paraphrase_iff I τ, ?_, fun h => drift (congrArg Meaning.referent h),
    drift, rfl, by decide, rfl, ?_⟩
  · intros
    exact not_congr ⟨fun ⟨hr, hc⟩ => Meaning.ext hr hc, fun h => h ▸ ⟨rfl, rfl⟩⟩
  · intro V R A C I
    constructor
    · rintro ⟨τ, h⟩ t _ ⟨v, rfl⟩
      exact ⟨τ t v, (paraphrase_iff I τ).mp h t v⟩
    · intro covers
      choose τ hτ using fun t v => covers t (Set.mem_range_self v)
      exact ⟨τ, (paraphrase_iff I τ).mpr hτ⟩
  · apply (paraphrase_iff ..).mpr
    intro t v
    cases t <;> cases v <;> rfl

/-! ## Cross-modal geometry and external grounding -/

structure Modalities (X R₁ R₂ K : Type*) where
  f₁ : X → R₁
  f₂ : X → R₂
  sim₁ : R₁ → R₁ → K
  sim₂ : R₂ → R₂ → K

abbrev ScoreTables (X K : Type*) := (X → X → K) × (X → X → K)

variable {X R₁ R₂ K : Type*}

def Modalities.Aligned (m : Modalities X R₁ R₂ K) : Prop :=
  ∀ x y, m.sim₁ (m.f₁ x) (m.f₁ y) = m.sim₂ (m.f₂ x) (m.f₂ y)

def Modalities.scores (m : Modalities X R₁ R₂ K) (π : Equiv.Perm X) : ScoreTables X K :=
  (fun x y => m.sim₁ (m.f₁ (π x)) (m.f₁ (π y)), fun x y => m.sim₂ (m.f₂ (π x)) (m.f₂ (π y)))

/-- Either representation may be relabelled while the other stays fixed.
Recovery is tested at each displaced referent using both full score tables. -/
def GeometryWall (m : Modalities X R₁ R₂ K) (σ : Equiv.Perm X) : Prop :=
  m.scores σ = m.scores 1 ∧
  (∀ x y, m.sim₁ (m.f₁ (σ x)) (m.f₁ (σ y)) = m.sim₂ (m.f₂ x) (m.f₂ y)) ∧
  (∃ x, σ x ≠ x) ∧
  ∀ x, σ x ≠ x → ¬ ∃ locate : ScoreTables X K → X, ∀ π, locate (m.scores π) = π x

private theorem geometryWall_of_symmetry (m : Modalities X R₁ R₂ K) (aligned : m.Aligned)
    (σ : Equiv.Perm X) (nontrivial : σ ≠ 1)
    (symmetry : ∀ x y, m.sim₁ (m.f₁ (σ x)) (m.f₁ (σ y)) = m.sim₁ (m.f₁ x) (m.f₁ y)) :
    GeometryWall m σ := by
  have cross x y := (symmetry x y).trans (aligned x y)
  have same : m.scores σ = m.scores 1 := Prod.ext
    (funext fun x => funext (symmetry x))
    (funext fun x => funext fun y => (aligned (σ x) (σ y)).symm.trans (cross x y))
  refine ⟨same, cross, ?_, fun x moved => ?_⟩
  · by_contra! fixed
    exact nontrivial (Equiv.ext fixed)
  · exact no_functional_of_fiber_separation (obs := m.scores)
      (target := fun π => π x) same moved

open DDF.MindAndLanguage.SemanticsReferenceAndTruth (GroundingProbe Model)
open DDF.UnifiedReality.MindBioAndFormation.MindSemanticsAndContextuality
  (grounding_budget_probe_and_singleton_equivalence)

/-- The external probes from K.MND.050 identify designated objects in each model. -/
def GroundingAgrees {X : Type*} [DecidableEq X] (anchors : Set X) (σ : Equiv.Perm X) : Prop :=
  ∀ a : anchors, ∀ M : Model X,
    (GroundingProbe.mk true a.val).read (M.transport σ) = (GroundingProbe.mk true a.val).read M

private theorem grounding_determines_identity_iff {X : Type*} [Nonempty X] [DecidableEq X]
    (anchors : Set X) :
    (∀ σ : Equiv.Perm X, GroundingAgrees anchors σ → σ = 1) ↔ anchorsᶜ.Subsingleton := by
  have probe := (grounding_budget_probe_and_singleton_equivalence anchors).1
  constructor
  · intro rigid x hx y hy
    have fixed : GroundingAgrees anchors (Equiv.swap x y) := (probe _).mpr fun a ha =>
      Equiv.swap_apply_of_ne_of_ne (fun h => hx (h ▸ ha)) (fun h => hy (h ▸ ha))
    simpa only [Equiv.swap_apply_left, Equiv.Perm.one_apply] using
      (Equiv.congr_fun (rigid _ fixed) x).symm
  · intro last σ agrees
    have fixed := (probe σ).mp agrees
    apply Equiv.ext
    intro x
    by_cases hx : x ∈ anchors
    · exact fixed x hx
    · apply last _ hx
      intro inside
      have h : σ x = x := σ.injective (fixed (σ x) inside)
      exact hx (h ▸ inside)

/-- Shortest path length on the four-cycle, computed in either cyclic direction. -/
def cycleDistance (x y : Fin 4) : ℕ := min (x - y).val (y - x).val

/-- Coordinates of the four vertices in cyclic order around the Boolean square. -/
def squareBits : Fin 4 → Bool × Bool := ![(false, false), (true, false), (true, true), (false, true)]

def hammingDistance (p q : Bool × Bool) : ℕ :=
  (if p.1 = q.1 then 0 else 1) + (if p.2 = q.2 then 0 else 1)

def squareModalities : Modalities (Fin 4) (Fin 4) (Bool × Bool) ℕ :=
  ⟨id, squareBits, cycleDistance, hammingDistance⟩

open DDF.FrontierDiscovery.FiniteVocabularyCompressionAndFramingReversal (rot4)

def threeAnchors : Finset (Fin 4) := {0, 1, 2}

def CycleGroundingWitness : Prop :=
  squareModalities.Aligned ∧
  (∀ x y, (cycleDistance x y = 0 ↔ x = y) ∧ cycleDistance x y = cycleDistance y x) ∧
  (∀ x y z, cycleDistance x z ≤ cycleDistance x y + cycleDistance y z) ∧
  cycleDistance 0 1 = 1 ∧ cycleDistance 0 2 = 2 ∧
  GeometryWall squareModalities rot4 ∧ rot4 0 ≠ 0 ∧
  threeAnchors.card = 3 ∧ (∀ σ, GroundingAgrees (threeAnchors : Set (Fin 4)) σ ↔ σ = 1) ∧
  ∃ ρ : Equiv.Perm (Fin 4), GeometryWall squareModalities ρ ∧ ρ 1 ≠ 1 ∧
    GroundingAgrees {0, 2} ρ

private theorem cycleGrounding_witness : CycleGroundingWitness := by
  have aligned : squareModalities.Aligned := by unfold Modalities.Aligned; decide
  have rotation : rot4 0 ≠ 0 := by decide
  let ρ : Equiv.Perm (Fin 4) := Equiv.swap 1 3
  have reflection : ρ 1 ≠ 1 := by decide
  have last : (threeAnchors : Set (Fin 4))ᶜ.Subsingleton := by
    change ∀ x : Fin 4, x ∉ threeAnchors → ∀ y : Fin 4, y ∉ threeAnchors → x = y
    decide
  refine ⟨aligned, by decide, by decide, rfl, rfl,
    geometryWall_of_symmetry _ aligned rot4 (fun h => rotation (Equiv.congr_fun h 0)) (by decide),
    rotation, rfl, ?_, ρ,
    geometryWall_of_symmetry _ aligned ρ (fun h => reflection (Equiv.congr_fun h 1)) (by decide),
    reflection, ?_⟩
  · intro σ
    exact ⟨(grounding_determines_identity_iff _).mpr last σ, fun h => h ▸ fun _ _ => rfl⟩
  · apply ((grounding_budget_probe_and_singleton_equivalence ({0, 2} : Set (Fin 4))).1 ρ).mpr
    decide

/-- Pairwise alignment leaves displaced referents ambiguous. External probes
fix the identity for arbitrary permutations precisely when at most one point
is unanchored. The exact alignment hypothesis idealizes a question studied by
[Huh et al.](https://proceedings.mlr.press/v235/huh24a.html) and
[Gröger et al.](https://proceedings.mlr.press/v306/groger26a.html). -/
theorem cross_modal_convergence_automorphism_wall :
    (∀ {X : Type u} {R₁ : Type v} {R₂ : Type w} {K : Type z}
      (m : Modalities X R₁ R₂ K), m.Aligned → ∀ σ : Equiv.Perm X, σ ≠ 1 →
      (∀ x y, m.sim₁ (m.f₁ (σ x)) (m.f₁ (σ y)) = m.sim₁ (m.f₁ x) (m.f₁ y)) →
      GeometryWall m σ) ∧
    (∀ {X : Type u} [Nonempty X] [DecidableEq X] (anchors : Set X),
      (∀ σ : Equiv.Perm X, GroundingAgrees anchors σ → σ = 1) ↔ anchorsᶜ.Subsingleton) ∧
    CycleGroundingWitness :=
  ⟨fun m => geometryWall_of_symmetry m, fun K => grounding_determines_identity_iff K,
    cycleGrounding_witness⟩

/-! ## Countable names and finite proofs of universal laws -/

/-- Diagonalize on even bits and store an arbitrary valuation on odd bits.
Thus the omitted set itself contains a copy of the entire valuation space. -/
private theorem omitted_valuations {V : Type*} [Countable V] (f : List V → ℕ → Bool) :
    Nonempty ((ℕ → Bool) ↪ {s : ℕ → Bool // s ∉ Set.range f}) := by
  obtain ⟨word, covers⟩ := exists_surjective_nat (List V)
  let extend (bits : ℕ → Bool) (n : ℕ) :=
    if n % 2 = 0 then !(f (word (n / 2)) n) else bits (n / 2)
  have omitted (bits : ℕ → Bool) : extend bits ∉ Set.range f := by
    rintro ⟨w, hw⟩
    obtain ⟨i, rfl⟩ := covers w
    have bit := congrFun hw (2 * i)
    have even : (2 * i) % 2 = 0 := by omega
    have half : 2 * i / 2 = i := by omega
    exact (Bool.not_ne_self _) (by simpa only [extend, even, ite_true, half] using bit.symm)
  refine ⟨⟨fun b => ⟨extend b, omitted b⟩, ?_⟩⟩
  intro a b hab
  funext i
  have bit := congrFun (congrArg Subtype.val hab) (2 * i + 1)
  have odd : (2 * i + 1) % 2 ≠ 0 := by omega
  have half : (2 * i + 1) / 2 = i := by omega
  simpa only [extend, odd, ite_false, half] using bit

private theorem bit_capacity (B k : ℕ) :
    (∃ f : Fin (2 ^ B) → Fin (k + 1), Surjective f) ↔ k + 1 ≤ 2 ^ B := by
  constructor
  · rintro ⟨f, onto⟩
    simpa only [Fintype.card_fin] using Fintype.card_le_of_surjective f onto
  · intro bound
    refine ⟨fun x => ⟨x.val % (k + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩, fun y => ?_⟩
    exact ⟨⟨y.val, y.isLt.trans_le bound⟩, Fin.ext (Nat.mod_eq_of_lt y.isLt)⟩

/-- A two-letter alphabet of instructions acting on a natural-number register. -/
inductive LawStep where
  | increment
  | double
  deriving DecidableEq

instance : Fintype LawStep where
  elems := {.increment, .double}
  complete step := by cases step <;> decide

def runLaw : List LawStep → ℕ → ℕ
  | [], n => n
  | .increment :: rest, n => runLaw rest (n + 1)
  | .double :: rest, n => runLaw rest (2 * n)

private theorem runLaw_affine (p : List LawStep) : ∃ a b : ℕ, ∀ n, runLaw p n = a * n + b := by
  induction p with
  | nil => exact ⟨1, 0, fun n => by simp [runLaw]⟩
  | cons step rest ih =>
    obtain ⟨a, b, h⟩ := ih
    cases step with
    | increment =>
      refine ⟨a, a + b, fun n => ?_⟩
      rw [runLaw, h]
      ring
    | double =>
      refine ⟨a * 2, b, fun n => ?_⟩
      rw [runLaw, h]
      ring

/-- Two evaluations certify agreement of these finite programs on every input. -/
private theorem runLaw_eq_iff (p q : List LawStep) :
    (∀ n, runLaw p n = runLaw q n) ↔ runLaw p 0 = runLaw q 0 ∧ runLaw p 1 = runLaw q 1 := by
  refine ⟨fun h => ⟨h 0, h 1⟩, ?_⟩
  rintro ⟨atZero, atOne⟩
  obtain ⟨a, b, hp⟩ := runLaw_affine p
  obtain ⟨c, d, hq⟩ := runLaw_affine q
  simp only [hp, hq, Nat.mul_zero, Nat.zero_add] at atZero
  simp only [hp, hq, Nat.mul_one, atZero, Nat.add_left_inj] at atOne
  intro n
  rw [hp, hq, atZero, atOne]

open LawStep (increment double)

/-- Cardinal limitations on naming and memory coexist with an exact finite
test for universal arithmetic laws and concrete programs that it distinguishes. -/
theorem finite_alphabet_uncountable_omission_and_finite_laws :
    (∀ {V : Type u} [Countable V], ¬ ∃ f : List V → (ℕ → Bool), Surjective f) ∧
    (∀ {V : Type u} [Countable V] (f : List V → ℕ → Bool),
      Nonempty ((ℕ → Bool) ↪ {s : ℕ → Bool // s ∉ Set.range f})) ∧
    (∀ (B : ℕ) (f : Fin (2 ^ B) → Fin (2 ^ B + 1)), ¬ Surjective f) ∧
    (∀ B k : ℕ, (∃ f : Fin (2 ^ B) → Fin (k + 1), Surjective f) ↔ k + 1 ≤ 2 ^ B) ∧
    (∀ p q : List LawStep, (∀ n, runLaw p n = runLaw q n) ↔
      runLaw p 0 = runLaw q 0 ∧ runLaw p 1 = runLaw q 1) ∧
    (∀ n, runLaw [increment, double] n = runLaw [double, increment, increment] n ∧
      runLaw [increment, double] n ≠ runLaw [double, increment] n) := by
  refine ⟨?_, fun f => omitted_valuations f, ?_, bit_capacity, runLaw_eq_iff, ?_⟩
  · rintro V _ ⟨f, onto⟩
    obtain ⟨e⟩ := omitted_valuations f
    exact (e (fun _ => false)).property (onto _)
  · intro B f onto
    have h := (bit_capacity B (2 ^ B)).mp ⟨f, onto⟩
    omega
  · have equal := (runLaw_eq_iff [increment, double] [double, increment, increment]).mpr
        ⟨rfl, rfl⟩
    exact fun n => ⟨equal n, by simp only [runLaw]; omega⟩

/-! ## Compositional thought and the verbal channel -/

inductive ThoughtExpr where
  | literal (value : ℤ)
  | sub (left right : ThoughtExpr)
  | bracket (body : ThoughtExpr)

def evalThought : ThoughtExpr → ℤ
  | .literal a => a
  | .sub left right => evalThought left - evalThought right
  | .bracket body => evalThought body

structure VerbalChannel where
  encode : ThoughtExpr → Option String

def silentChannel : VerbalChannel := ⟨fun _ => none⟩

inductive ThoughtToken where
  | numeral (value : ℤ)
  | minus
  | openBracket
  | closeBracket

/-- The bag counts every numeral, subtraction sign, and bracket, with multiplicity. -/
def tokenBag : ThoughtExpr → Multiset ThoughtToken
  | .literal a => {.numeral a}
  | .sub left right => {.minus} + (tokenBag left + tokenBag right)
  | .bracket body => {.openBracket, .closeBracket} + tokenBag body

def bagChannel (render : Multiset ThoughtToken → Option String) : VerbalChannel :=
  ⟨render ∘ tokenBag⟩

def ThoughtToken.text : ThoughtToken → String
  | .numeral a => toString a
  | .minus => "-"
  | .openBracket => "("
  | .closeBracket => ")"

/-- Report every token in lexical order, including repetitions. -/
def sortedReport (bag : Multiset ThoughtToken) : Option String :=
  some (" ".intercalate ((bag.map ThoughtToken.text).sort))

def difference (a b : ℤ) : ThoughtExpr := .sub (.literal a) (.literal b)

def rightGrouped (a b c : ℤ) : ThoughtExpr := .sub (.literal a) (.bracket (difference b c))

def leftGrouped (a b c : ℤ) : ThoughtExpr := .sub (.bracket (difference a b)) (.literal c)

private theorem reverse_bag (a b : ℤ) : tokenBag (difference a b) = tokenBag (difference b a) := by
  simp only [difference, tokenBag]
  ac_rfl

private theorem regroup_bag (a b c : ℤ) :
    tokenBag (rightGrouped a b c) = tokenBag (leftGrouped a b c) := by
  simp only [rightGrouped, leftGrouped, difference, tokenBag]
  ac_rfl

def SurfaceCollisions (channel : VerbalChannel) : Prop :=
  (∀ a b, channel.encode (difference a b) = channel.encode (difference b a)) ∧
  (∀ a b c, channel.encode (rightGrouped a b c) = channel.encode (leftGrouped a b c)) ∧
  ¬ ∃ predict : Option String → ℤ, ∀ e, predict (channel.encode e) = evalThought e

private theorem rendered_bag_collisions (render : Multiset ThoughtToken → Option String) :
    SurfaceCollisions (bagChannel render) := by
  refine ⟨fun a b => congrArg render (reverse_bag a b),
    fun a b c => congrArg render (regroup_bag a b c), ?_⟩
  exact no_functional_of_fiber_separation (obs := (bagChannel render).encode) (target := evalThought)
    (congrArg render (reverse_bag 9 4)) (by decide)

/-- Reversal changes the value exactly when the operands differ. Regrouping
changes it exactly when the last operand is nonzero. Both distinctions survive
total silence and collide under every verbal rendering of a token bag. The
arithmetic tasks and their cognitive interpretation are discussed by
[Varley et al. (2005)](https://doi.org/10.1073/pnas.0407470102) and
[Fedorenko et al. (2024)](https://doi.org/10.1038/s41586-024-07522-w). -/
theorem nonlinguistic_thought_dissociated_from_verbal_channel :
    (∀ a b, evalThought (difference a b) ≠ evalThought (difference b a) ↔ a ≠ b) ∧
    (∀ a b c, evalThought (rightGrouped a b c) ≠ evalThought (leftGrouped a b c) ↔ c ≠ 0) ∧
    (∀ e, silentChannel.encode e = none) ∧ SurfaceCollisions silentChannel ∧
    (∀ render, SurfaceCollisions (bagChannel render)) ∧
    (¬ ∃ predict : Multiset ThoughtToken → ℤ, ∀ e, predict (tokenBag e) = evalThought e) ∧
    (∀ e, ∃ report, (bagChannel sortedReport).encode e = some report) ∧
    (∃ report, (bagChannel sortedReport).encode (difference 9 4) = some report ∧
      (bagChannel sortedReport).encode (difference 4 9) = some report) ∧
    evalThought (difference 9 4) = 5 ∧ evalThought (difference 4 9) = -5 ∧
    evalThought (rightGrouped 9 4 2) = 7 ∧ evalThought (leftGrouped 9 4 2) = 3 := by
  refine ⟨?_, ?_, fun _ => rfl, rendered_bag_collisions (fun _ => none),
    rendered_bag_collisions, ?_, fun _ => ⟨_, rfl⟩, ?_, rfl, rfl, rfl, rfl⟩
  · intro a b
    change a - b ≠ b - a ↔ a ≠ b
    omega
  · intro a b c
    change a - (b - c) ≠ (a - b) - c ↔ c ≠ 0
    omega
  · exact no_functional_of_fiber_separation (obs := tokenBag) (target := evalThought)
      (reverse_bag 9 4) (by decide)
  · exact ⟨_, rfl, (rendered_bag_collisions sortedReport).1 4 9⟩

/-- The five universal statements and their witnesses, packaged for registration. -/
theorem language_metaphor_drift_and_finite_minds_master :
    (type_of% structural_metaphor_apophatic_necessity.{u,v}) ∧
    (type_of% diachronic_drift_paraphrase_beats_frozen_repetition.{u,v,w,z}) ∧
    (type_of% cross_modal_convergence_automorphism_wall.{u,v,w,z}) ∧
    (type_of% finite_alphabet_uncountable_omission_and_finite_laws.{u}) ∧
    (type_of% nonlinguistic_thought_dissociated_from_verbal_channel) :=
  ⟨structural_metaphor_apophatic_necessity, diachronic_drift_paraphrase_beats_frozen_repetition,
    cross_modal_convergence_automorphism_wall, finite_alphabet_uncountable_omission_and_finite_laws,
    nonlinguistic_thought_dissociated_from_verbal_channel⟩

end DDF.UnifiedReality.MindBioAndFormation.LanguageMetaphorDriftAndFiniteMinds

open Lean in
run_cmd do
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  for (name, _) in (← getEnv).constants.map₂.toList do
    for dep in ← collectAxioms name do
      unless allowed.contains dep do
        throwError "{name} depends on {dep}"
