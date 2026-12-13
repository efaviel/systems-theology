import Mathlib.CategoryTheory.Monad.Types
import Mathlib.Data.Set.Functor
import Mathlib.Probability.ProbabilityMassFunction.Constructions
import Mathlib.Tactic.NormNum

/-!
# Deterministic laws, probabilistic beliefs, and branching possibilities

A state transition with values in the identity monad specifies one successor. A finite
distribution assigns weights to successors, and a set records the available successors.
Forgetting weights commutes with sequential composition. Its image can be described exactly,
and the symmetry of a fair coin obstructs a natural choice of a deterministic outcome.
-/

namespace DDF.DeepReality.CategoryTheoryMonadsAndEffects

open CategoryTheory
open scoped ENNReal NNReal

universe u v w

noncomputable section

/-- A normalized discrete law on an arbitrary type, with finitely many positive masses. -/
structure FDist (X : Type u) where
  pmf : PMF X
  finite_support : pmf.support.Finite

namespace FDist

variable {X : Type u} {Y : Type v} {Z : Type w}

@[ext] theorem ext {p q : FDist X} (h : p.pmf = q.pmf) : p = q := by
  cases p
  cases q
  cases h
  rfl

/-- The possible outcomes of a stochastic transition. -/
def support (p : FDist X) : Set X := p.pmf.support

theorem support_nonempty (p : FDist X) : p.support.Nonempty := p.pmf.support_nonempty

/-- A point mass realizes a deterministic successor as a probabilistic one. -/
def dirac (x : X) : FDist X :=
  ⟨PMF.pure x, by simp⟩

/-- Push a law forward along an ordinary function. -/
def map (f : X → Y) (p : FDist X) : FDist Y :=
  ⟨p.pmf.map f, by rw [PMF.support_map]; exact p.finite_support.image f⟩

/-- Mix the laws of a kernel using the input distribution as mixing weights. -/
def bind (p : FDist X) (k : X → FDist Y) : FDist Y :=
  ⟨p.pmf.bind (fun x ↦ (k x).pmf), by
    rw [PMF.support_bind]
    exact p.finite_support.biUnion fun x _ ↦ (k x).finite_support⟩

@[simp] theorem support_dirac (x : X) : (dirac x).support = {x} :=
  PMF.support_pure x

@[simp] theorem support_map (p : FDist X) (f : X → Y) :
    (p.map f).support = f '' p.support := PMF.support_map f p.pmf

@[simp] theorem support_bind (p : FDist X) (k : X → FDist Y) :
    (p.bind k).support = ⋃ x ∈ p.support, (k x).support :=
  PMF.support_bind p.pmf _

theorem mem_support_bind (p : FDist X) (k : X → FDist Y) (y : Y) :
    y ∈ (p.bind k).support ↔ ∃ x ∈ p.support, y ∈ (k x).support :=
  PMF.mem_support_bind_iff _ _ _

/-- The law of total probability as an actual finite sum over reachable inputs. -/
theorem bind_mass (p : FDist X) (k : X → FDist Y) (y : Y) :
    (p.bind k).pmf y = ∑ x ∈ p.finite_support.toFinset, p.pmf x * (k x).pmf y := by
  change (∑' x, p.pmf x * (k x).pmf y) = _
  apply tsum_eq_sum
  intro x hx
  have hx' : x ∉ p.pmf.support := fun h ↦ hx (p.finite_support.mem_toFinset.mpr h)
  rw [(p.pmf.apply_eq_zero_iff x).mpr hx', zero_mul]

@[simp] theorem dirac_bind (x : X) (k : X → FDist Y) :
    (dirac x).bind k = k x := ext (PMF.pure_bind _ _)

@[simp] theorem bind_dirac (p : FDist X) : p.bind dirac = p :=
  ext (PMF.bind_pure _)

theorem bind_assoc (p : FDist X) (k : X → FDist Y) (l : Y → FDist Z) :
    (p.bind k).bind l = p.bind (fun x ↦ (k x).bind l) :=
  ext (PMF.bind_bind _ _ _)

theorem map_id (p : FDist X) : p.map id = p := ext (PMF.map_id _)

theorem map_map (p : FDist X) (f : X → Y) (g : Y → Z) :
    (p.map f).map g = p.map (g ∘ f) := ext (PMF.map_comp _ _ _)

instance : _root_.Monad FDist where
  pure := dirac
  map := map
  bind := bind

instance : LawfulMonad FDist.{u} := LawfulMonad.mk'
  (id_map := map_id)
  (pure_bind := dirac_bind)
  (bind_assoc := bind_assoc)
  (bind_pure_comp := fun _ _ ↦ ext rfl)

theorem dirac_injective : Function.Injective (dirac : X → FDist X) := by
  intro x y h
  exact Set.singleton_injective (by simpa only [support_dirac] using congrArg support h)

/-- A singleton support characterizes the embedded deterministic state exactly. -/
theorem support_eq_singleton_iff (p : FDist X) (x : X) :
    p.support = {x} ↔ p = dirac x := by
  refine ⟨fun h ↦ ext (PMF.ext fun y ↦ ?_), fun h ↦ h ▸ support_dirac x⟩
  by_cases hy : y = x
  · subst y
    exact ((p.pmf.apply_eq_one_iff x).mpr h).trans (PMF.pure_apply_self x).symm
  · have hy' : y ∉ p.support := by simpa only [h, Set.mem_singleton_iff] using hy
    exact ((p.pmf.apply_eq_zero_iff y).mpr hy').trans (PMF.pure_apply_of_ne x y hy).symm

/-- Event conditioning renormalizes the retained mass. A witness ensures positive evidence. -/
def condition (p : FDist X) (s : Set X) (h : ∃ x ∈ s, x ∈ p.support) : FDist X :=
  ⟨p.pmf.filter s h, by
    change ∃ x ∈ s, x ∈ p.pmf.support at h
    rw [PMF.support_filter]
    exact p.finite_support.subset Set.inter_subset_right⟩

theorem support_condition (p : FDist X) (s : Set X) (h) :
    (p.condition s h).support = s ∩ p.support := PMF.support_filter h

/-- An observed outcome with positive prior mass gives a point posterior. -/
theorem condition_singleton (p : FDist X) (x : X) (hx : x ∈ p.support) :
    p.condition {x} ⟨x, rfl, hx⟩ = dirac x := by
  apply (support_eq_singleton_iff _ _).mp
  rw [support_condition, Set.inter_eq_left]
  exact Set.singleton_subset_iff.mpr hx

end FDist

attribute [local instance] Set.monad

/-- An ordinary law returns a single state. -/
abbrev lawMonad := CategoryTheory.Monad.id (Type u)

/-- A stochastic arrow may branch with normalized, finite weights. -/
def beliefMonad : CategoryTheory.Monad (Type u) := ofTypeMonad FDist

/-- A possibility arrow permits an arbitrary set of successors, including the empty set. -/
def agencyMonad : CategoryTheory.Monad (Type u) := ofTypeMonad Set

/-- The unit of any monad sends ordinary transitions to pure transitions. -/
def fromIdentity (T : CategoryTheory.Monad (Type u)) : lawMonad ⟶ T where
  app := T.η.app
  naturality := T.η.naturality
  app_η X := Category.id_comp _
  app_μ X := by
    change 𝟙 X ≫ T.η.app X = (T.η.app X ≫ T.η.app (T.obj X)) ≫ T.μ.app X
    rw [Category.id_comp, Category.assoc, T.left_unit, Category.comp_id]

/-- Dirac embedding as a morphism in the category of monads. -/
def lawToBelief : lawMonad.{u} ⟶ beliefMonad := fromIdentity _

/-- Singleton embedding as a morphism in the category of monads. -/
def lawToAgency : lawMonad.{u} ⟶ agencyMonad := fromIdentity _

@[simp] theorem lawToBelief_apply {X : Type u} (x : X) :
    lawToBelief.app X x = FDist.dirac x := rfl

@[simp] theorem lawToAgency_apply {X : Type u} (x : X) :
    lawToAgency.app X x = ({x} : Set X) := rfl

/-- Support is a monad morphism. Multiplication becomes union over the outer support. -/
def beliefToAgency : beliefMonad.{u} ⟶ agencyMonad where
  app X := ↾(@FDist.support X)
  naturality := by
    intro X Y f
    exact ConcreteCategory.hom_ext _ _ fun p ↦ p.support_map f
  app_η X := ConcreteCategory.hom_ext _ _ FDist.support_dirac
  app_μ X := by
    apply ConcreteCategory.hom_ext
    intro p
    change FDist (FDist X) at p
    change (FDist.bind p id).support = ⋃ s ∈ (p.map FDist.support).support, s
    simp only [FDist.support_bind, FDist.support_map, Set.biUnion_image, id_eq]

@[simp] theorem beliefToAgency_apply {X : Type u} (p : FDist X) :
    beliefToAgency.app X p = p.support := rfl

/-- Both paths from deterministic laws to possibilities agree as monad morphisms. -/
theorem embedding_triangle : lawToBelief.{u} ≫ beliefToAgency = lawToAgency := by
  apply MonadHom.ext'
  funext X
  exact ConcreteCategory.hom_ext _ _ FDist.support_dirac

/-- A monad morphism with injective components is monic. -/
theorem mono_of_injective_components {S T : CategoryTheory.Monad (Type u)} (i : S ⟶ T)
    (hi : ∀ X, Function.Injective (i.app X)) : Mono i := by
  constructor
  intro R f g h
  apply MonadHom.ext'
  funext X
  exact ConcreteCategory.hom_ext _ _ fun x ↦
    hi X (congrArg (fun k : R ⟶ T ↦ k.app X x) h)

instance : Mono lawToBelief.{u} :=
  mono_of_injective_components _ fun _ ↦ FDist.dirac_injective

instance : Mono lawToAgency.{u} :=
  mono_of_injective_components _ fun _ ↦ Set.singleton_injective

section Kernels

variable {X Y Z : Type u}

/-- Two distinct laws remain distinct when viewed as probabilistic kernels. -/
theorem dirac_kernel_injective :
    Function.Injective (fun (f : X → Y) x ↦ FDist.dirac (f x)) :=
  fun _ _ h ↦ funext fun x ↦ FDist.dirac_injective (congrFun h x)

/-- Two distinct laws remain distinct when viewed as branching relations. -/
theorem singleton_kernel_injective :
    Function.Injective (fun (f : X → Y) x ↦ ({f x} : Set Y)) :=
  fun _ _ h ↦ funext fun x ↦ Set.singleton_injective (congrFun h x)

/-- A composed stochastic kernel has exactly the relationally reachable endpoints. -/
theorem support_kernel_comp (k : X → FDist Y) (l : Y → FDist Z) (x : X) (z : Z) :
    z ∈ ((k x).bind l).support ↔ ∃ y ∈ (k x).support, z ∈ (l y).support :=
  FDist.mem_support_bind _ _ _

end Kernels

namespace FDist

variable {X : Type u}

/-- Every nonempty finite set occurs as a support. Normalize its counting weights. -/
theorem exists_support_of_finite (s : Set X) (hs : s.Finite) (hne : s.Nonempty) :
    ∃ p : FDist X, p.support = s := by
  classical
  let w (x : X) : ℝ≥0∞ := if x ∈ s then 1 else 0
  have hsum : (∑' x, w x) = (hs.toFinset.card : ℝ≥0∞) := by
    calc
      _ = ∑ x ∈ hs.toFinset, w x :=
        tsum_eq_sum fun _ hx ↦ ite_eq_right (fun h ↦ hx (hs.mem_toFinset.mpr h))
      _ = ∑ _x ∈ hs.toFinset, (1 : ℝ≥0∞) :=
        Finset.sum_congr rfl fun _ hx ↦ ite_eq_left (hs.mem_toFinset.mp hx)
      _ = _ := by simp
  have hc : hs.toFinset.card ≠ 0 := Finset.card_ne_zero.mpr (by simpa using hne)
  let q := PMF.normalize w (by simpa [hsum] using hc) (by simp [hsum])
  have hq : q.support = s := by
    ext x
    simp [q, w]
  exact ⟨⟨q, hq ▸ hs⟩, hq⟩

theorem mem_range_support_iff (s : Set X) :
    s ∈ Set.range (@support X) ↔ s.Finite ∧ s.Nonempty := by
  constructor
  · rintro ⟨p, rfl⟩
    exact ⟨p.finite_support, p.support_nonempty⟩
  · rintro ⟨hfin, hne⟩
    exact exists_support_of_finite s hfin hne

/-- A binary law with specified masses on true and false. -/
def coin (t f : ℝ≥0) (h : t + f = 1) : FDist Bool where
  pmf := PMF.ofFintype (fun b : Bool ↦ ↑(if b then t else f)) (by
    simpa [Fintype.sum_bool, ← ENNReal.coe_add] using congrArg ENNReal.ofNNReal h)
  finite_support := Set.toFinite _

theorem coin_mass (t f : ℝ≥0) (h) (b : Bool) :
    (coin t f h).pmf b = ↑(if b then t else f) := rfl

theorem support_coin (t f : ℝ≥0) (h) (ht : t ≠ 0) (hf : f ≠ 0) :
    (coin t f h).support = Set.univ := by
  apply Set.eq_univ_of_forall
  intro b
  change (coin t f h).pmf b ≠ 0
  cases b <;> simp [coin_mass, ht, hf]

def fairCoin : FDist Bool := coin (1 / 2) (1 / 2) (by norm_num)

def biasedCoin : FDist Bool := coin (3 / 4) (1 / 4) (by norm_num)

theorem fair_support : fairCoin.support = Set.univ :=
  support_coin _ _ _ (by norm_num) (by norm_num)

theorem biased_support : biasedCoin.support = Set.univ :=
  support_coin _ _ _ (by norm_num) (by norm_num)

theorem fair_ne_biased : fairCoin ≠ biasedCoin := by
  intro h
  have hm := congrArg (fun p : FDist Bool ↦ p.pmf true) h
  change ((1 / 2 : ℝ≥0) : ℝ≥0∞) = ((3 / 4 : ℝ≥0) : ℝ≥0∞) at hm
  exact (by norm_num : (1 / 2 : ℝ≥0) ≠ 3 / 4) (ENNReal.coe_injective hm)

/-- Relabeling the faces preserves a fair coin. -/
theorem map_not_fair : fairCoin.map Bool.not = fairCoin := by
  apply ext
  apply PMF.ext
  intro b
  change fairCoin.pmf.map Bool.not b = fairCoin.pmf b
  cases b <;> simp [PMF.map_apply, tsum_fintype, fairCoin, coin_mass]

end FDist

private theorem bool_univ_ne_singleton (b : Bool) : Set.univ ≠ ({b} : Set Bool) := by
  intro h
  have hm : (!b) ∈ ({b} : Set Bool) := h ▸ Set.mem_univ _
  cases b <;> simp_all

/-- A fair binary transition cannot be the Dirac image of a deterministic output. -/
theorem fair_outside_law : FDist.fairCoin ∉ Set.range (lawToBelief.app Bool) := by
  rintro ⟨b, hb⟩
  exact bool_univ_ne_singleton b (FDist.fair_support.symm.trans
    ((FDist.support_eq_singleton_iff _ _).mpr hb.symm))

/-- Both Boolean alternatives form a branching transition outside the singleton embedding. -/
theorem both_outside_law : (Set.univ : Set Bool) ∉ Set.range (lawToAgency.app Bool) := by
  rintro ⟨b, hb⟩
  exact bool_univ_ne_singleton b hb.symm

/-- Support forgets the odds of two explicit binary experiments. -/
theorem support_not_injective : ¬ Function.Injective (beliefToAgency.app Bool) :=
  fun hinj ↦ FDist.fair_ne_biased (hinj (FDist.fair_support.trans FDist.biased_support.symm))

/-- A symmetry fixing an effect forces any natural deterministic evaluation to select
a fixed point of the underlying symmetry. -/
theorem fixed_point_of_naturality {F : Type u ⥤ Type u} (e : F ⟶ 𝟭 (Type u))
    {X : Type u} (f : X → X) (p : F.obj X) (hp : F.map (↾f) p = p) :
    f (e.app X p) = e.app X p := by
  have h := types_congr_hom (e.naturality (↾f)) p
  change e.app X (F.map (↾f) p) = f (e.app X p) at h
  exact h.symm.trans (congrArg (e.app X) hp)

/-- No natural deterministic evaluation of finite distributions exists, even before
requiring compatibility with monad multiplication. -/
theorem no_belief_evaluation : IsEmpty (beliefMonad.{u}.toFunctor ⟶ 𝟭 (Type u)) := by
  constructor
  intro e
  let liftBit : Bool → ULift.{u} Bool := ULift.up
  let flip (b : ULift.{u} Bool) : ULift.{u} Bool := ⟨!b.down⟩
  let p := FDist.fairCoin.map liftBit
  have hp : p.map flip = p := calc
    _ = FDist.fairCoin.map (flip ∘ liftBit) := FDist.map_map _ _ _
    _ = (FDist.fairCoin.map Bool.not).map liftBit :=
      (FDist.map_map FDist.fairCoin Bool.not liftBit).symm
    _ = p := by rw [FDist.map_not_fair]
  have h := fixed_point_of_naturality e flip p hp
  have hb : (!(e.app _ p).down) = (e.app _ p).down := congrArg ULift.down h
  exact (Bool.not_eq_self _).mp hb

/-- At the empty type the empty branch would have to produce an element. -/
theorem no_agency_evaluation : IsEmpty (agencyMonad.{u}.toFunctor ⟶ 𝟭 (Type u)) :=
  ⟨fun e ↦ (e.app PEmpty (∅ : Set PEmpty)).elim⟩

/-- Neither deterministic embedding admits a retraction in the category of monads.
Indeed, both reverse hom types are empty. -/
theorem no_reverse_monad_morphisms :
    IsEmpty (beliefMonad.{u} ⟶ lawMonad) ∧ IsEmpty (agencyMonad.{u} ⟶ lawMonad) :=
  ⟨⟨fun r ↦ no_belief_evaluation.false r.toNatTrans⟩,
   ⟨fun r ↦ no_agency_evaluation.false r.toNatTrans⟩⟩

end

end DDF.DeepReality.CategoryTheoryMonadsAndEffects
