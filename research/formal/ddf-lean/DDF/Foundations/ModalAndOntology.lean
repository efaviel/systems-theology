import Mathlib.Basic.Rel
import Mathlib.Combinatorics.Digraph.Basic
import Mathlib.Data.Set.Image
import Mathlib.Data.Set.Subsingleton
import Mathlib.Logic.Equiv.Basic
import Mathlib.Logic.Relation
import Mathlib.Order.Filter.Extr
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.Setoid.Basic

/-!
# Accessibility, observable symmetries, and identity

Frame validity ranges over sets of worlds. A restricted language specifies which
sets of observations it can express. Closure under necessity also depends on
the observations available at successor worlds.

Matching states may share a bearer. Independence from the candidate set and
invariance under relabeling impose separate conditions on a verdict.
-/

namespace DDF.Foundations.ModalAndOntology

universe u v t

/-- A frame with world type `W` and accessibility relation `access`. -/
structure KripkeFrame (W : Type u) where
  access : W → W → Prop

namespace KripkeFrame

variable {W : Type u} (F : KripkeFrame W)

/-- Every world accesses every world. -/
def universal (W : Type u) : KripkeFrame W := ⟨fun _ _ => True⟩

/-- View accessibility as a directed graph, allowing loops. -/
def toDigraph : Digraph W := ⟨F.access⟩

/-- View accessibility as a Mathlib set relation. -/
def toSetRel : SetRel W W := {p | F.access p.1 p.2}

/-- Necessity at a world quantifies over its accessible worlds. -/
def box (P : Set W) : Set W := {w | ∀ v, F.access w v → v ∈ P}

/-- Possibility at a world has an accessible witness. -/
def dia (P : Set W) : Set W := {w | ∃ v, F.access w v ∧ v ∈ P}

theorem box_eq_core (P : Set W) : F.box P = F.toSetRel.core P := by
  ext w
  exact ⟨fun h _ hv => h _ hv, fun h _ hv => h hv⟩

theorem dia_eq_preimage (P : Set W) : F.dia P = F.toSetRel.preimage P := by
  ext w
  exact exists_congr fun _ => and_comm

@[simp] theorem mem_universal_box (P : Set W) (w : W) :
    w ∈ (universal W).box P ↔ ∀ v, v ∈ P :=
  ⟨fun h v => h v trivial, fun h v _ => h v⟩

@[simp] theorem mem_universal_dia (P : Set W) (w : W) :
    w ∈ (universal W).dia P ↔ P.Nonempty :=
  ⟨fun ⟨v, _, hv⟩ => ⟨v, hv⟩, fun ⟨v, hv⟩ => ⟨v, trivial, hv⟩⟩

theorem box_mono {P Q : Set W} (h : P ⊆ Q) : F.box P ⊆ F.box Q :=
  fun _ hw v hv => h (hw v hv)

/-- Necessity commutes with quantification over a fixed domain. -/
theorem box_forall {ι : Sort v} (p : ι → Set W) (w : W) :
    w ∈ F.box {v | ∀ i, v ∈ p i} ↔ ∀ i, w ∈ F.box (p i) :=
  ⟨fun h i v hv => h v hv i, fun h v hv i => h i v hv⟩

/-- K distributes a necessary implication over a necessary premise. -/
theorem axiomK (P Q : Set W) :
    F.box {w | w ∈ P → w ∈ Q} ⊆ {w | w ∈ F.box P → w ∈ F.box Q} :=
  fun _ himp hp v hv => himp v hv (hp v hv)

/-- A proposition true at every world is necessary at every world. -/
theorem necessitation {P : Set W} (h : ∀ w, w ∈ P) : ∀ w, w ∈ F.box P :=
  fun _ v _ => h v

/-- T characterizes reflexivity. Its converse tests the successor set of each world. -/
theorem validT_iff_refl : (∀ P : Set W, F.box P ⊆ P) ↔ Std.Refl F.access := by
  constructor
  · intro h
    exact ⟨fun w => h {v | F.access w v} (fun _ hv => hv)⟩
  · intro h P w hw
    exact hw w (h.refl w)

/-- B characterizes symmetry. A singleton proposition recovers the reverse edge. -/
theorem validB_iff_symm : (∀ P : Set W, P ⊆ F.box (F.dia P)) ↔ Std.Symm F.access := by
  constructor
  · intro h
    constructor
    intro w v hwv
    obtain ⟨z, hvz, hz⟩ := h {w} (Set.mem_singleton w) v hwv
    exact (Set.mem_singleton_iff.mp hz) ▸ hvz
  · intro h P w hw v hwv
    exact ⟨w, h.symm w v hwv, hw⟩

/-- 4 characterizes transitivity. Testing the successor set recovers a composite edge. -/
theorem valid4_iff_trans :
    (∀ P : Set W, F.box P ⊆ F.box (F.box P)) ↔ IsTrans W F.access := by
  constructor
  · intro h
    exact ⟨fun w v z hwv hvz => h {t | F.access w t} (fun _ hv => hv) v hwv z hvz⟩
  · intro h P w hw v hwv z hvz
    exact hw z (h.trans w v z hwv hvz)

/-- In a right Euclidean frame, successors of a common world access each other. -/
def Euclidean : Prop := ∀ ⦃w v z⦄, F.access w v → F.access w z → F.access v z

/-- On reflexive transitive frames necessity is idempotent. -/
theorem box_box_eq (hr : Std.Refl F.access) (ht : IsTrans W F.access) (P : Set W) :
    F.box (F.box P) = F.box P :=
  Set.Subset.antisymm (F.validT_iff_refl.mpr hr _) (F.valid4_iff_trans.mpr ht _)

/-- Reflexivity and right Euclideanness characterize equivalence frames. -/
theorem s5_iff : Equivalence F.access ↔ Std.Refl F.access ∧ F.Euclidean := by
  constructor
  · intro h
    exact ⟨⟨h.refl⟩, fun _ _ _ xy xz => h.trans (h.symm xy) xz⟩
  · rintro ⟨hr, he⟩
    have hs {x y} (h : F.access x y) := he h (hr.refl x)
    exact ⟨hr.refl, hs, fun xy yz => he (hs xy) yz⟩

/-- 5 characterizes the right Euclidean property. -/
theorem valid5_iff_euclidean :
    (∀ P : Set W, F.dia P ⊆ F.box (F.dia P)) ↔ F.Euclidean := by
  constructor
  · intro h w v z hwv hwz
    obtain ⟨t, hvt, ht⟩ := h {z} ⟨z, hwz, Set.mem_singleton z⟩ v hwv
    exact (Set.mem_singleton_iff.mp ht) ▸ hvt
  · rintro h P w ⟨z, hwz, hz⟩ v hwv
    exact ⟨z, h hwv hwz, hz⟩

/-- Truth at `w` implies necessity for all propositions exactly when every successor is `w`. -/
theorem collapseAt_iff (w : W) :
    (∀ P : Set W, w ∈ P → w ∈ F.box P) ↔ ∀ v, F.access w v → v = w := by
  constructor
  · intro h
    exact h {w} (Set.mem_singleton w)
  · intro h P hw v hv
    exact (h v hv) ▸ hw

/-- Global modal collapse holds exactly for subrelations of equality, including at dead ends. -/
theorem collapse_iff : (∀ P : Set W, P ⊆ F.box P) ↔ F.access ≤ Eq := by
  constructor
  · intro h w v hwv
    exact ((F.collapseAt_iff w).mp (fun P hw => h P hw) v hwv).symm
  · intro h P w
    exact (F.collapseAt_iff w).mpr (fun v hv => (h w v hv).symm) P

/-- Necessity is the identity operator exactly on the equality frame. -/
theorem box_eq_self_iff : (∀ P : Set W, F.box P = P) ↔ F.access = Eq := by
  constructor
  · intro h
    apply le_antisymm
    · exact F.collapse_iff.mp fun P => (h P).ge
    · exact refl_iff_eq_le.mp (F.validT_iff_refl.mp fun P => (h P).le)
  · intro h P
    ext w
    change (∀ v, F.access w v → v ∈ P) ↔ w ∈ P
    rw [h]
    simp

/-- Persistence of all expressible observations characterizes equality along edges
when the language can distinguish every unequal ordered pair in the indicated direction. -/
theorem collapse_preimage_iff_of_separating {O : Type v} (obs : W → O) (language : Set (Set O))
    (separates : ∀ a b : O, a ≠ b → ∃ Q ∈ language, a ∈ Q ∧ b ∉ Q) :
    (∀ Q ∈ language, obs ⁻¹' Q ⊆ F.box (obs ⁻¹' Q)) ↔ F.access ≤ (Setoid.ker obs).r := by
  constructor
  · intro h w v hwv
    change obs w = obs v
    by_contra hne
    obtain ⟨Q, hQ, hw, hv⟩ := separates _ _ hne
    exact hv (h Q hQ hw v hwv)
  · intro h Q _ w hw v hwv
    change obs v ∈ Q
    exact (Setoid.ker_def.mp (h w v hwv)) ▸ hw

/-- With the full predicate language, singletons distinguish all observations. -/
theorem collapse_preimage_iff {O : Type v} (obs : W → O) :
    (∀ Q : Set O, obs ⁻¹' Q ⊆ F.box (obs ⁻¹' Q)) ↔ F.access ≤ (Setoid.ker obs).r := by
  simpa using F.collapse_preimage_iff_of_separating obs Set.univ
    (fun a b hab => ⟨{a}, Set.mem_univ _, Set.mem_singleton _, fun hb => hab hb.symm⟩)

/-- Every frame with at most one world validates collapse. -/
theorem collapse_of_subsingleton [Subsingleton W] (P : Set W) : P ⊆ F.box P :=
  (F.collapse_iff.mpr fun w v _ => Subsingleton.elim w v) P

/-- The universal relation on two worlds. -/
def twoWorld : KripkeFrame Bool := universal Bool

/-- Accessibility in the countermodel is an equivalence relation. -/
theorem twoWorld_equivalence : Equivalence twoWorld.access :=
  ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩

/-- The singleton `{false}` is true at `false` and fails at its accessible alternative. -/
theorem twoWorld_noncollapse :
    false ∈ ({false} : Set Bool) ∧ false ∉ twoWorld.box {false} := by
  refine ⟨Set.mem_singleton _, fun h => ?_⟩
  exact Bool.noConfusion (Set.mem_singleton_iff.mp (h true trivial))

end KripkeFrame

section Observables

variable {S : Type u} {O : Type v}

/-- A target factors through attainable observations exactly when it is constant on fibers.
Restricting the readout to the range also covers empty target types. -/
theorem readout_exists_iff {T : Type t} (observe : S → O) (target : S → T) :
    (∃ readout : Set.range observe → T, ∀ x, readout (Set.rangeFactorization observe x) = target x) ↔
      ∀ x y, observe x = observe y → target x = target y := by
  constructor
  · rintro ⟨readout, h⟩ x y hxy
    exact (h x).symm.trans ((congrArg readout (Subtype.ext hxy)).trans (h y))
  · intro h
    exact ⟨target ∘ Set.rangeSplitting observe, fun x => h _ _ (Set.apply_rangeSplitting observe _)⟩

/-- Two distinct target values in a single observation fiber preclude a readout. -/
theorem no_readout_of_collision {T : Type t} {observe : S → O} {target : S → T} {x y : S}
    (hobs : observe x = observe y) (ht : target x ≠ target y) :
    ¬ ∃ readout : Set.range observe → T, ∀ z, readout (Set.rangeFactorization observe z) = target z :=
  fun h => ht ((readout_exists_iff observe target).mp h x y hobs)

/-- A predicate factors through an observation map `obs : S → O` if and only if it is
constant on every fiber of `obs`. -/
theorem factors_through_pred_iff (obs : S → O) (P : S → Prop) :
    (∃ judge : O → Prop, ∀ z, judge (obs z) ↔ P z) ↔
      ∀ x y, obs x = obs y → (P x ↔ P y) := by
  constructor
  · rintro ⟨judge, h⟩ x y hxy
    rw [← h x, ← h y, hxy]
  · intro h
    refine ⟨fun o => ∃ z, obs z = o ∧ P z, fun z => ?_⟩
    constructor
    · rintro ⟨w, hwo, hPw⟩
      exact (h w z hwo).mp hPw
    · intro hPz
      exact ⟨z, rfl, hPz⟩

/-- Fiber-Quotient Blindness (predicate form): if two states share identical observations
`obs x = obs y` while disagreeing on `P` (`P x ∧ ¬ P y`), then no downstream predicate
classifier on `O` can decide `P`. -/
theorem no_classifier_of_fiber_separation {obs : S → O} {P : S → Prop} {x y : S}
    (hobs : obs x = obs y) (hPx : P x) (hnPy : ¬ P y) :
    ¬ ∃ judge : O → Prop, ∀ z, judge (obs z) ↔ P z :=
  fun h => hnPy (((factors_through_pred_iff obs P).mp h x y hobs).mp hPx)

/-- Fiber-Quotient Blindness (Boolean classifier form): if `obs x = obs y` with
`P x ∧ ¬ P y`, no Boolean classifier `D : O → Bool` can satisfy `∀ z, (D (obs z) = true) ↔ P z`. -/
theorem no_bool_classifier_of_fiber_separation {obs : S → O} {P : S → Prop} {x y : S}
    (hobs : obs x = obs y) (hPx : P x) (hnPy : ¬ P y) :
    ¬ ∃ D : O → Bool, ∀ z, (D (obs z) = true) ↔ P z := by
  rintro ⟨D, hD⟩
  exact no_classifier_of_fiber_separation hobs hPx hnPy ⟨fun o => D o = true, hD⟩

/-- Fiber-Quotient Blindness (functional form): if `obs x = obs y` while `target x ≠ target y`,
no total downstream function `f : O → T` can recover `target` on all states. -/
theorem no_functional_of_fiber_separation {T : Type t} {obs : S → O} {target : S → T} {x y : S}
    (hobs : obs x = obs y) (ht : target x ≠ target y) :
    ¬ ∃ f : O → T, ∀ z, f (obs z) = target z := by
  rintro ⟨f, hf⟩
  exact ht ((hf x).symm.trans ((congrArg f hobs).trans (hf y)))

/-- A total function `target : S → T` factors through `obs : S → O` into an inhabited
codomain `T` if and only if `target` is constant on fibers of `obs`. -/
theorem factors_through_fun_iff {T : Type t} [Nonempty T] (obs : S → O) (target : S → T) :
    (∃ f : O → T, ∀ z, f (obs z) = target z) ↔
      ∀ x y, obs x = obs y → target x = target y := by
  constructor
  · rintro ⟨f, hf⟩ x y hxy
    exact (hf x).symm.trans ((congrArg f hxy).trans (hf y))
  · intro h
    classical
    obtain ⟨t₀⟩ := ‹Nonempty T›
    refine ⟨fun o => if ho : ∃ z, obs z = o then target ho.choose else t₀, fun z => ?_⟩
    have hex : ∃ w, obs w = obs z := ⟨z, rfl⟩
    dsimp only
    rw [dite_eq_left hex]
    exact h hex.choose z hex.choose_spec

/-- A bijection between two state spaces that preserves the value of every observation. -/
abbrev QualitativeIso {B : Type t} (left : S → O) (right : B → O) :=
  {e : S ≃ B // ∀ x, right (e x) = left x}

namespace QualitativeIso

variable {B : Type t} {left : S → O} {right : B → O} (e : QualitativeIso left right)

abbrev relabel : S ≃ B := e.val

theorem preserves (x : S) : right (e.relabel x) = left x := e.property x

end QualitativeIso

/-- Observations on a fixed carrier agree up to relabeling. -/
def qualitativeSetoid (S : Type u) (O : Type v) : Setoid (S → O) where
  r f g := Nonempty (QualitativeIso f g)
  iseqv := {
    refl := fun _ => ⟨⟨Equiv.refl _, fun _ => rfl⟩⟩
    symm := by
      rintro _ _ ⟨⟨e, he⟩⟩
      exact ⟨⟨e.symm, fun y => by simpa using (he (e.symm y)).symm⟩⟩
    trans := by
      rintro _ _ _ ⟨⟨e, he⟩⟩ ⟨⟨f, hf⟩⟩
      exact ⟨⟨e.trans f, fun x => (hf (e x)).trans (he x)⟩⟩ }

/-- Observation assignments modulo bijective relabeling of states. -/
abbrev QualitativeProfile (S : Type u) (O : Type v) := Quotient (qualitativeSetoid S O)

def qualitativeView (obs : S → O) : QualitativeProfile S O := Quotient.mk _ obs

theorem qualitativeView_eq_iff {f g : S → O} :
    qualitativeView f = qualitativeView g ↔ Nonempty (QualitativeIso f g) := Quotient.eq

/-- An evaluation descends uniquely to profiles exactly when relabeling preserves it. -/
theorem qualitative_factorization_iff {T : Type t} (evaluate : (S → O) → T) :
    (∃! f : QualitativeProfile S O → T, ∀ x, f (qualitativeView x) = evaluate x) ↔
      ∀ x y, QualitativeIso x y → evaluate x = evaluate y := by
  constructor
  · rintro ⟨f, hf, _⟩ x y e
    exact (hf x).symm.trans ((congrArg f (qualitativeView_eq_iff.mpr ⟨e⟩)).trans (hf y))
  · intro h
    refine ⟨Quotient.lift evaluate (fun x y ⟨e⟩ => h x y e), fun _ => rfl, ?_⟩
    intro g hg
    funext q
    exact Quotient.inductionOn q hg

/-- Isomorphic assignments have the same score and hence the same maximality test on a menu. -/
theorem qualitative_maxima_agree {T : Type t} [Preorder T] (score : QualitativeProfile S O → T)
    (menu : Set (S → O)) {x y : S → O} (i : QualitativeIso x y) :
    IsMaxOn (score ∘ qualitativeView) menu x ↔ IsMaxOn (score ∘ qualitativeView) menu y := by
  simp only [isMaxOn_iff, Function.comp_apply, qualitativeView_eq_iff.mpr ⟨i⟩]

/-- Whether a specified observation occurs is well defined on profiles. -/
def ContainsObservation (o : O) : QualitativeProfile S O → Prop :=
  Quotient.lift (fun f => o ∈ Set.range f) (by
    rintro f g ⟨⟨e, he⟩⟩
    apply propext
    constructor
    · rintro ⟨x, rfl⟩
      exact ⟨e x, he x⟩
    · rintro ⟨y, rfl⟩
      exact ⟨e.symm y, by simpa using (he (e.symm y)).symm⟩)

/-- Permutations of states that preserve the entire observable signature. -/
abbrev ObservablePerm (obs : S → O) := QualitativeIso obs obs

/-- A predicate invariant under every observable-preserving permutation. -/
def ObservableInvariant (obs : S → O) (P : Set S) : Prop :=
  ∀ (e : ObservablePerm obs) (x : S), x ∈ P ↔ e.val x ∈ P

/-- The permutation orbits are precisely the fibers of the observation map.
For equal observations, exchanging just the two states supplies the permutation. -/
theorem exists_observablePerm_iff (obs : S → O) (x y : S) :
    (∃ e : ObservablePerm obs, e.val x = y) ↔ Setoid.ker obs x y := by
  constructor
  · rintro ⟨e, rfl⟩
    exact (e.property x).symm
  · intro h
    classical
    exact ⟨⟨Equiv.swap x y, Equiv.apply_swap_eq_self (Setoid.ker_def.mp h)⟩,
      Equiv.swap_apply_left x y⟩

/-- Indifference follows from symmetry even if the states themselves are distinct. -/
theorem indifference {obs : S → O} {P : Set S} (hP : ObservableInvariant obs P)
    {x y : S} (h : obs x = obs y) : x ∈ P ↔ y ∈ P := by
  obtain ⟨e, rfl⟩ := (exists_observablePerm_iff obs x y).mpr h
  exact hP e x

/-- An invariant predicate is exactly a preimage of a predicate on observations. -/
theorem observableInvariant_iff_preimage (obs : S → O) (P : Set S) :
    ObservableInvariant obs P ↔ ∃ Q : Set O, P = obs ⁻¹' Q := by
  constructor
  · intro h
    refine ⟨obs '' P, Set.ext fun x => ⟨fun hx => ⟨x, hx, rfl⟩, ?_⟩⟩
    rintro ⟨y, hy, heq⟩
    exact (indifference h heq).mp hy
  · rintro ⟨Q, rfl⟩ e x
    change obs x ∈ Q ↔ obs (e.val x) ∈ Q
    rw [e.property]

/-- All qualitatively invariant truths persist along accessibility exactly when no
edge changes the observations. -/
theorem KripkeFrame.collapse_invariant_iff (F : KripkeFrame S) (obs : S → O) :
    (∀ P : Set S, ObservableInvariant obs P → P ⊆ F.box P) ↔ F.access ≤ (Setoid.ker obs).r := by
  constructor
  · intro h
    exact (F.collapse_preimage_iff obs).mp fun Q =>
      h _ ((observableInvariant_iff_preimage obs _).mpr ⟨Q, rfl⟩)
  · intro h P hP
    obtain ⟨Q, rfl⟩ := (observableInvariant_iff_preimage obs P).mp hP
    exact (F.collapse_preimage_iff obs).mpr h Q

/-- Observation values attained by worlds accessible from `x`. -/
def KripkeFrame.successorObservations (F : KripkeFrame S) (obs : S → O) (x : S) : Set O :=
  obs '' {y | F.access x y}

theorem KripkeFrame.mem_box_preimage_iff (F : KripkeFrame S) (obs : S → O) (Q : Set O) (x : S) :
    x ∈ F.box (obs ⁻¹' Q) ↔ F.successorObservations obs x ⊆ Q := by
  exact ⟨fun h _ ⟨y, hy, heq⟩ => heq ▸ h y hy, fun h y hy => h ⟨y, hy, rfl⟩⟩

/-- Necessity preserves observable invariance exactly when equal current observations
give equal sets of successor observations. The test also distinguishes dead ends. -/
theorem KripkeFrame.box_preserves_invariance_iff (F : KripkeFrame S) (obs : S → O) :
    (∀ P, ObservableInvariant obs P → ObservableInvariant obs (F.box P)) ↔
      ∀ x y, obs x = obs y → F.successorObservations obs x = F.successorObservations obs y := by
  constructor
  · intro h
    have transfer (x y : S) (hxy : obs x = obs y) :
        F.successorObservations obs x ⊆ F.successorObservations obs y := by
      let Q := F.successorObservations obs y
      have hy : y ∈ F.box (obs ⁻¹' Q) := (F.mem_box_preimage_iff obs Q y).mpr Set.Subset.rfl
      have inv := h _ ((observableInvariant_iff_preimage obs _).mpr ⟨Q, rfl⟩)
      exact (F.mem_box_preimage_iff obs Q x).mp ((indifference inv hxy).mpr hy)
    exact fun x y hxy => Set.Subset.antisymm (transfer x y hxy) (transfer y x hxy.symm)
  · intro h P hP
    obtain ⟨Q, rfl⟩ := (observableInvariant_iff_preimage obs P).mp hP
    intro e x
    rw [F.mem_box_preimage_iff, F.mem_box_preimage_iff, h (e.val x) x (e.property x)]

/-- Some predicate of an index separates the states exactly when their index values differ. -/
theorem exists_index_separator_iff (index : S → O) (x y : S) :
    (∃ Q : Set O, index x ∈ Q ∧ index y ∉ Q) ↔ index x ≠ index y := by
  constructor
  · rintro ⟨Q, hx, hy⟩ h
    exact hy (h ▸ hx)
  · intro h
    exact ⟨{index x}, Set.mem_singleton _, fun hy => h (Set.mem_singleton_iff.mp hy).symm⟩

/-- The predicate selecting the original bearer breaks a qualitative symmetry
when the replacement carries another index. -/
theorem index_fiber_not_invariant {I : Type*} {obs : S → O} (index : S → I)
    {x y : S} (hobs : obs x = obs y) (hindex : index x ≠ index y) :
    ¬ ObservableInvariant obs (index ⁻¹' {index x}) := by
  intro h
  have hy := (indifference h hobs).mp (Set.mem_singleton (index x))
  exact hindex (Set.mem_singleton_iff.mp hy).symm

end Observables

section Branching

variable {A : Type u} {R : A → A → Prop}

/-- An accessible state has a predecessor-free ancestor on a finite path, possibly itself. -/
theorem exists_root_of_acc {x : A} (hx : Acc R x) :
    ∃ a, (∀ b, ¬ R b a) ∧ Relation.ReflTransGen R a x := by
  induction hx with
  | intro x _ ih =>
    by_cases h : ∃ b, R b x
    · obtain ⟨b, hb⟩ := h
      obtain ⟨a, ha, path⟩ := ih b hb
      exact ⟨a, ha, path.tail hb⟩
    · exact ⟨x, fun b hb => h ⟨b, hb⟩, .refl⟩

/-- Two successors in distinct equivalence classes cannot both represent their predecessor. -/
theorem not_both_related (hR : Equivalence R) {x y : A} (hxy : ¬ R x y) (p : A) :
    ¬ (R p x ∧ R p y) :=
  fun ⟨hx, hy⟩ => hxy (hR.trans (hR.symm hx) hy)

/-- A matching criterion with separated branches is insufficient for identity with `p`. -/
theorem branching_nonidentity (hR : Equivalence R) {dup : A → A → Prop} {p x y : A}
    (hx : dup p x) (hy : dup p y) (hxy : ¬ R x y) :
    ¬ ∀ z, dup p z → R p z :=
  fun h => not_both_related hR hxy p ⟨h x hx, h y hy⟩

/-- A setoid accepting every duplicate edge can separate `x` and `y` exactly when no
finite zigzag of duplicate edges connects them. -/
theorem exists_separating_setoid_iff (dup : A → A → Prop) (x y : A) :
    (∃ r : Setoid A, dup ≤ r.r ∧ ¬ r x y) ↔ ¬ Relation.EqvGen dup x y := by
  constructor
  · rintro ⟨r, hle, hsep⟩ h
    exact hsep (r.iseqv.eqvGen_iff.mp (Relation.EqvGen.mono hle x y h))
  · intro h
    exact ⟨Relation.EqvGen.setoid dup, Relation.EqvGen.rel, h⟩

/-- The candidate `x` is the unique matching state record present. -/
def UniqueContinuation (dup : A → A → Prop) (candidates : Set A) (p x : A) : Prop :=
  let matching := candidates ∩ {z | dup p z}
  x ∈ matching ∧ matching.Subsingleton

/-- Candidate-set independence for a fixed predecessor and a fixed present candidate. -/
def PairIntrinsic (verdict : Set A → A → A → Prop) : Prop :=
  ∀ (c d : Set A) (p x : A), x ∈ c → x ∈ d → (verdict c p x ↔ verdict d p x)

/-- Relabeling by a matching automorphism that fixes the predecessor preserves the verdict. -/
def MatchingEquivariant (dup : A → A → Prop) (verdict : Set A → A → A → Prop) : Prop :=
  ∀ (p : A) (e : dup ≃r dup), e p = p → ∀ (c : Set A) (x : A),
    verdict c p x ↔ verdict (e '' c) p (e x)

/-- Relabeling the candidates preserves uniqueness of the matching record. -/
theorem matchingEquivariant_uniqueContinuation (dup : A → A → Prop) :
    MatchingEquivariant dup (UniqueContinuation dup) := by
  intro p e hp c x
  have map_match (z : A) : dup p (e z) ↔ dup p z := by
    simpa only [hp] using (e.map_rel_iff : dup (e p) (e z) ↔ dup p z)
  have image : e '' c ∩ {z | dup p z} = e '' (c ∩ {z | dup p z}) := by
    ext y
    constructor
    · rintro ⟨⟨z, hz, rfl⟩, hd⟩
      exact ⟨z, ⟨hz, (map_match z).mp hd⟩, rfl⟩
    · rintro ⟨z, ⟨hz, hd⟩, rfl⟩
      exact ⟨⟨z, hz, rfl⟩, (map_match z).mpr hd⟩
  simp only [UniqueContinuation, image, e.injective.mem_set_image,
    e.injective.subsingleton_image_iff]

/-- Present candidates interchanged by a predecessor-fixing symmetry receive the same
verdict in any two menus when both independence and equivariance hold. -/
theorem verdict_iff_of_matching_symmetry {dup : A → A → Prop} {verdict : Set A → A → A → Prop}
    (hi : PairIntrinsic verdict) (he : MatchingEquivariant dup verdict) {p x : A}
    (e : dup ≃r dup) (hp : e p = p) {c d : Set A} (hx : x ∈ c) (hy : e x ∈ d) :
    verdict c p x ↔ verdict d p (e x) :=
  (he p e hp c x).trans (hi _ d p (e x) ⟨x, hx, rfl⟩ hy)

/-- The present matching records represent exactly one bearer, represented by `x`. -/
def UniqueBearerContinuation {B : Type v} (bearer : A → B) (dup : A → A → Prop)
    (candidates : Set A) (p x : A) : Prop :=
  let matching := candidates ∩ {z | dup p z}
  x ∈ matching ∧ (bearer '' matching).Subsingleton

theorem uniqueBearerContinuation_iff {B : Type v} {bearer : A → B} {dup : A → A → Prop}
    {c : Set A} {p x : A} :
    UniqueBearerContinuation bearer dup c p x ↔
      x ∈ c ∧ dup p x ∧ ∀ y ∈ c, dup p y → bearer y = bearer x := by
  constructor
  · rintro ⟨hx, hs⟩
    exact ⟨hx.1, hx.2, fun y hy hd => hs ⟨y, ⟨hy, hd⟩, rfl⟩ ⟨x, hx, rfl⟩⟩
  · rintro ⟨hx, hd, h⟩
    refine ⟨⟨hx, hd⟩, ?_⟩
    rintro _ ⟨y, hy, rfl⟩ _ ⟨z, hz, rfl⟩
    exact (h y hy.1 hy.2).trans (h z hz.1 hz.2).symm

/-- Counting bearers by the identity map recovers uniqueness of the state record. -/
@[simp] theorem uniqueBearerContinuation_id (dup : A → A → Prop) (c : Set A) (p x : A) :
    UniqueBearerContinuation id dup c p x ↔ UniqueContinuation dup c p x := by
  simp [UniqueBearerContinuation, UniqueContinuation]

/-- Bearer uniqueness is independent of other candidates precisely when all matches
of each predecessor share a bearer. The proof tests singleton and unrestricted menus. -/
theorem pairIntrinsic_uniqueBearerContinuation_iff {B : Type v} (bearer : A → B)
    (dup : A → A → Prop) :
    PairIntrinsic (UniqueBearerContinuation bearer dup) ↔
      ∀ p x y, dup p x → dup p y → bearer x = bearer y := by
  constructor
  · intro h p x y hx hy
    have alone : UniqueBearerContinuation bearer dup {x} p x :=
      uniqueBearerContinuation_iff.mpr ⟨rfl, hx, fun _ hz _ => congrArg bearer hz⟩
    have allMatches := (h {x} Set.univ p x rfl (Set.mem_univ _)).mp alone
    exact ((uniqueBearerContinuation_iff.mp allMatches).2.2 y (Set.mem_univ _) hy).symm
  · intro h c d p x hxc hxd
    simp only [uniqueBearerContinuation_iff]
    exact ⟨fun hc => ⟨hxd, hc.2.1, fun y _ hy => h p y x hy hc.2.1⟩,
      fun hd => ⟨hxc, hd.2.1, fun y _ hy => h p y x hy hd.2.1⟩⟩

/-- Adding one other match reverses the verdict for the original pair. -/
theorem uniquenessGate_changes_on_branch {dup : A → A → Prop} {p x y : A}
    (hx : dup p x) (hy : dup p y) (hxy : x ≠ y) :
    UniqueContinuation dup {x} p x ∧ ¬ UniqueContinuation dup {x, y} p x := by
  constructor
  · exact ⟨⟨Set.mem_singleton _, hx⟩, Set.subsingleton_singleton.anti Set.inter_subset_left⟩
  · intro h
    exact hxy (h.2 h.1 ⟨by simp, hy⟩)

/-- The uniqueness gate is intrinsic on all candidate sets exactly when matching is
already single-valued at each predecessor. -/
theorem pairIntrinsic_uniqueContinuation_iff (dup : A → A → Prop) :
    PairIntrinsic (UniqueContinuation dup) ↔ ∀ p, {z | dup p z}.Subsingleton := by
  constructor
  · intro h p x hx y hy
    by_contra hxy
    obtain ⟨alone, branched⟩ := uniquenessGate_changes_on_branch hx hy hxy
    exact branched ((h {x} {x, y} p x (by simp) (by simp)).mp alone)
  · intro h c d p x hxc hxd
    exact ⟨fun hc => ⟨⟨hxd, hc.1.2⟩, (h p).anti Set.inter_subset_right⟩,
      fun hd => ⟨⟨hxc, hd.1.2⟩, (h p).anti Set.inter_subset_right⟩⟩

end Branching

namespace Counterexamples

/-- Two interchangeable successors of a single predecessor. -/
def forkMatch (p x : Fin 3) : Prop := p = 0 ∧ x ≠ 0

/-- Preferring the record labeled 1 is independent of the menu, yet the permutation
exchanging the two matches at 0 reverses that preference. -/
theorem named_copy_breaks_symmetry :
    let verdict := fun (c : Set (Fin 3)) (_ x : Fin 3) => x ∈ c ∧ x = 1
    PairIntrinsic verdict ∧ ¬ MatchingEquivariant forkMatch verdict := by
  intro verdict
  have hi : PairIntrinsic verdict := fun _ _ _ _ hx hy =>
    ⟨fun h => ⟨hy, h.2⟩, fun h => ⟨hx, h.2⟩⟩
  refine ⟨hi, fun he => ?_⟩
  have fixed : Equiv.swap (1 : Fin 3) 2 0 = 0 := by decide
  let e : forkMatch ≃r forkMatch :=
    { toEquiv := Equiv.swap 1 2
      map_rel_iff' := by
        intro a b
        simp only [forkMatch, ne_eq, Equiv.swap_apply_eq_iff, fixed] }
  have tie := verdict_iff_of_matching_symmetry hi he (p := 0) (x := 1) e fixed
    (Set.mem_univ _) (Set.mem_univ _)
  have rejected : e 1 ≠ 1 := by
    change Equiv.swap (1 : Fin 3) 2 1 ≠ 1
    decide
  exact rejected (tie.mp ⟨Set.mem_univ _, rfl⟩).2

/-- The two matching records in this menu represent the same bearer. -/
theorem two_records_one_bearer :
    let bearer := fun x : Fin 3 => x.val / 3
    UniqueBearerContinuation bearer forkMatch {1, 2} 0 1 ∧
      ¬ UniqueContinuation forkMatch {1, 2} 0 1 := by
  intro bearer
  refine ⟨uniqueBearerContinuation_iff.mpr ⟨by simp, ⟨rfl, by decide⟩, ?_⟩,
    (uniquenessGate_changes_on_branch (dup := forkMatch) (p := 0) (x := 1) (y := 2)
      ⟨rfl, by decide⟩ ⟨rfl, by decide⟩ (by decide)).2⟩
  intro y hy _
  rcases Set.mem_insert_iff.mp hy with rfl | hy
  · rfl
  · rw [Set.mem_singleton_iff.mp hy]
    decide

/-- First-coordinate tests persist although an edge changes the second coordinate.
The observation here is the whole pair. -/
theorem coarse_language_hides_change :
    let F : KripkeFrame (Bool × Bool) := ⟨fun x y => x.1 = y.1⟩
    let language := Set.range (fun Q : Set Bool => (Prod.fst : Bool × Bool → Bool) ⁻¹' Q)
    (∀ Q ∈ language, Q ⊆ F.box Q) ∧ ¬ F.access ≤ (Setoid.ker id).r := by
  intro F language
  constructor
  · rintro _ ⟨Q, rfl⟩
    exact (F.collapse_preimage_iff Prod.fst).mpr (fun _ _ h => h) Q
  · intro h
    have heq : (false, false) = (false, true) := h _ _ rfl
    exact Bool.noConfusion (congrArg Prod.snd heq)

/-- The constant observation makes every invariant predicate persistent. Necessity of
the empty predicate nevertheless distinguishes the dead end from the world with a loop. -/
theorem dead_end_breaks_box_invariance :
    let F : KripkeFrame Bool := ⟨fun x y => x = false ∧ y = false⟩
    let obs := fun _ : Bool => ()
    (∀ P, ObservableInvariant obs P → P ⊆ F.box P) ∧
      ObservableInvariant obs ∅ ∧ ¬ ObservableInvariant obs (F.box ∅) := by
  intro F obs
  refine ⟨(F.collapse_invariant_iff obs).mpr (fun _ _ _ => rfl), fun _ _ => Iff.rfl, ?_⟩
  intro h
  have dead : true ∈ F.box ∅ := fun _ edge => Bool.noConfusion edge.1
  have loop := (indifference h (x := true) (y := false) rfl).mp dead
  exact loop false ⟨rfl, rfl⟩

/-- On an empty frame every truth persists, but a dead end also necessitates falsity. -/
example :
    let F : KripkeFrame Bool := ⟨fun _ _ => False⟩
    (∀ P : Set Bool, P ⊆ F.box P) ∧ F.box ∅ ≠ ∅ := by
  intro F
  refine ⟨F.collapse_iff.mpr (fun _ _ h => h.elim), ?_⟩
  exact Set.nonempty_iff_ne_empty.mp ⟨false, fun _ h => h.elim⟩

/-- Necessity acts pointwise on the equality frame. -/
example (P : Set Bool) : (⟨Eq⟩ : KripkeFrame Bool).box P = P :=
  (KripkeFrame.box_eq_self_iff _).mpr rfl P

end Counterexamples

/-- Exact descent of a function restricted to a set of admissible states. -/
theorem readout_on_iff {α β γ : Type*} [Nonempty γ] (D : Set α) (obs : α → β) (tgt : α → γ) :
    (∃ r : β → γ, ∀ x ∈ D, r (obs x) = tgt x) ↔
      ∀ x ∈ D, ∀ y ∈ D, obs x = obs y → tgt x = tgt y := by
  simpa only [Subtype.forall] using
    (factors_through_fun_iff (fun x : D => obs x) (fun x : D => tgt x))

theorem readout_on_prop_iff {α β : Type*} (D : Set α) (obs : α → β) (P : α → Prop) :
    (∃ r : β → Prop, ∀ x ∈ D, r (obs x) ↔ P x) ↔
      ∀ x ∈ D, ∀ y ∈ D, obs x = obs y → (P x ↔ P y) := by
  simpa only [eq_iff_iff] using readout_on_iff D obs P

theorem no_readout_of_fiber_split {S O : Type*} {observe : S → O} {P : S → Prop} {x y : S}
    (h : observe x = observe y) (hx : P x) (hy : ¬ P y) :
    ¬ ∃ test : O → Prop, ∀ s, test (observe s) ↔ P s :=
  no_classifier_of_fiber_separation h hx hy

theorem exists_root_of_acc_inv {A : Type*} {R : A → A → Prop} {Inv : A → Prop} {x : A}
    (back : ∀ {a b}, R a b → Inv b → Inv a) (hx : Acc R x) (hi : Inv x) :
    ∃ a, Inv a ∧ (∀ b, ¬ R b a) ∧ Relation.ReflTransGen R a x := by
  obtain ⟨a, root, path⟩ := exists_root_of_acc hx
  refine ⟨a, ?_, root, path⟩
  clear hx
  induction path with
  | refl => exact hi
  | tail _ edge ih => exact ih (back edge hi)

/-- Löb validity for all predicates detects transitivity and converse well-foundedness. -/
theorem KripkeFrame.box_loeb_iff {W : Type*} (F : KripkeFrame W) :
    (∀ P : Set W, F.box {v | v ∈ F.box P → v ∈ P} ⊆ F.box P) ↔
      IsTrans W F.access ∧ WellFounded (flip F.access) := by
  constructor
  · intro valid
    constructor
    · constructor
      intro w y z hwy hyz
      by_contra hwz
      let P : Set W := {v | v ≠ y ∧ v ≠ z}
      have premise : w ∈ F.box {v | v ∈ F.box P → v ∈ P} := by
        intro v hwv hv
        refine ⟨?_, fun eq => hwz (eq ▸ hwv)⟩
        rintro rfl
        exact (hv z hyz).2 rfl
      exact (valid P premise y hwy).1 rfl
    · let P : Set W := {v | Acc (flip F.access) v}
      have step (v : W) : v ∈ F.box P → v ∈ P := fun h => Acc.intro v h
      exact ⟨fun w => step w (valid P (fun v _ => step v))⟩
  · rintro ⟨trans, wf⟩ P w hw y
    induction y using wf.induction with
    | h y ih =>
      intro hwy
      exact hw y hwy (fun z hyz => ih z hyz (trans.trans w y z hwy hyz))

end DDF.Foundations.ModalAndOntology
