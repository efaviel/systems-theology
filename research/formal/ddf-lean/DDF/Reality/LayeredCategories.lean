import DDF.Foundations.ModalAndOntology
import DDF.Foundations.InformationAndCoding
import Mathlib.CategoryTheory.Equivalence
import Mathlib.CategoryTheory.EqToHom
import Mathlib.CategoryTheory.Types.Basic
import Mathlib.Logic.Function.Iterate
import Mathlib.Order.RelIso.Basic
import Mathlib.Order.Setoid.Basic

/-!
# Layered categories of systems

Each projection keeps the underlying map and forgets a specified preservation law.
The examples distinguish faithfulness, lifting an individual map, and recovering an
object up to isomorphism. A separate branch over syntax models truth across contexts.
-/

namespace DDF.Reality.LayeredCategories

open CategoryTheory
open DDF.Foundations

universe u v w

/-- Additional structure on objects of a category, with its transport law for arrows. -/
structure LayerSignature (C : Type u) [Category.{v} C] where
  Fiber : C → Type w
  Preserves : {X Y : C} → Fiber X → Fiber Y → (X ⟶ Y) → Prop
  identity : ∀ {X} (a : Fiber X), Preserves a a (𝟙 X)
  compose : ∀ {X Y Z} {a : Fiber X} {b : Fiber Y} {c : Fiber Z}
    {f : X ⟶ Y} {g : Y ⟶ Z}, Preserves a b f → Preserves b c g → Preserves a c (f ≫ g)

/-- A system paired with one choice of structure from its fiber. -/
structure StructuredSystem {C : Type u} [Category.{v} C] (L : LayerSignature.{u,v,w} C) where
  base : C
  detail : L.Fiber base

namespace LayerSignature

variable {C : Type u} [Category.{v} C] (L : LayerSignature.{u,v,w} C)

instance : Category.{v} (StructuredSystem L) where
  Hom X Y := {f : X.base ⟶ Y.base // L.Preserves X.detail Y.detail f}
  id X := ⟨𝟙 X.base, L.identity X.detail⟩
  comp f g := ⟨f.val ≫ g.val, L.compose f.property g.property⟩
  id_comp _ := Subtype.ext (Category.id_comp _)
  comp_id _ := Subtype.ext (Category.comp_id _)
  assoc _ _ _ := Subtype.ext (Category.assoc _ _ _)

/-- Forget one enrichment. -/
abbrev projection : StructuredSystem L ⥤ C where
  obj := StructuredSystem.base
  map f := f.val

instance : L.projection.Faithful where
  map_injective := Subtype.ext

@[ext] theorem hom_ext {X Y : StructuredSystem L} {f g : X ⟶ Y}
    (h : L.projection.map f = L.projection.map g) : f = g :=
  L.projection.map_injective h

/-- The subtype membership criterion for lifting a specified map. -/
theorem lift_iff {X Y : StructuredSystem L} (f : X.base ⟶ Y.base) :
    (∃ g : X ⟶ Y, L.projection.map g = f) ↔ L.Preserves X.detail Y.detail f := by
  constructor
  · rintro ⟨g, rfl⟩
    exact g.property
  · exact fun h => ⟨⟨f, h⟩, rfl⟩

/-- A lower isomorphism lifts precisely when it preserves the structure in both directions. -/
theorem lift_iso_iff {X Y : StructuredSystem L} (i : X.base ≅ Y.base) :
    (∃ e : X ≅ Y, L.projection.mapIso e = i) ↔
      L.Preserves X.detail Y.detail i.hom ∧ L.Preserves Y.detail X.detail i.inv := by
  constructor
  · rintro ⟨e, rfl⟩
    exact ⟨e.hom.property, e.inv.property⟩
  · rintro ⟨forward, backward⟩
    exact ⟨{ hom := ⟨i.hom, forward⟩
             inv := ⟨i.inv, backward⟩
             hom_inv_id := Subtype.ext i.hom_inv_id
             inv_hom_id := Subtype.ext i.inv_hom_id }, Iso.ext rfl⟩

/-- A law assigning higher structure functorially gives a fully faithful section. -/
@[implicit_reducible] def realize (law : (X : C) → L.Fiber X)
    (natural : ∀ {X Y} (f : X ⟶ Y), L.Preserves (law X) (law Y) f) :
    C ⥤ StructuredSystem L where
  obj X := ⟨X, law X⟩
  map f := ⟨f, natural f⟩

variable (law : (X : C) → L.Fiber X)
  (natural : ∀ {X Y} (f : X ⟶ Y), L.Preserves (law X) (law Y) f)

instance : (L.realize law natural).Full where
  map_surjective f := ⟨f.val, Subtype.ext rfl⟩

instance : (L.realize law natural).Faithful where
  map_injective h := congrArg Subtype.val h

/-- Forgetting a functorial choice of structure recovers the base functorially. -/
def realizationSection : L.realize law natural ⋙ L.projection ≅ 𝟭 C := Iso.refl _

/-- Functorial enrichment identifies the base with the full subcategory of its realizations. -/
noncomputable def realizationEquivalence : C ≌ (L.realize law natural).EssImageSubcategory :=
  (L.realize law natural).toEssImage.asEquivalence

end LayerSignature

/-- Tokens with a binary formation rule, such as admissible adjacency. -/
structure SyntacticSystem where
  Token : Type u
  follows : Token → Token → Prop

instance : Category.{u} SyntacticSystem.{u} where
  Hom X Y := RelHom X.follows Y.follows
  id X := RelHom.id X.follows
  comp f g := g.comp f

instance {X Y : SyntacticSystem} : CoeFun (X ⟶ Y) (fun _ => X.Token → Y.Token) where
  coe f := RelHom.toFun f

/-- The carrier functor sends a formation-preserving map to its action on tokens. -/
abbrev tokens : SyntacticSystem.{u} ⥤ Type u where
  obj S := S.Token
  map f := TypeCat.ofHom f.toFun

instance : tokens.{u}.Faithful where
  map_injective h := RelHom.ext (fun x => congrArg (fun f => f x) h)

/-- The dynamics selects one legal successor and one conserved observable. -/
structure PhysicalDynamics (S : SyntacticSystem.{u}) (Quantity : Type v := by exact ℤ) where
  step : S.Token → S.Token
  legal : ∀ x, S.follows x (step x)
  charge : S.Token → Quantity
  conserved : ∀ x, charge (step x) = charge x

/-- Physical arrows intertwine evolution and preserve the value of the observable. -/
abbrev physicalLayerOver (Quantity : Type v) : LayerSignature SyntacticSystem.{u} where
  Fiber S := PhysicalDynamics S Quantity
  Preserves A B f := Function.Semiconj f A.step B.step ∧ ∀ x, B.charge (f x) = A.charge x
  identity _ := ⟨fun _ => rfl, fun _ => rfl⟩
  compose := fun ⟨hf, cf⟩ ⟨hg, cg⟩ =>
    ⟨fun x => (congrArg _ (hf x)).trans (hg _), fun x => (cg _).trans (cf x)⟩

abbrev physicalLayer := physicalLayerOver.{u,0} ℤ
abbrev PhysicalProcess := StructuredSystem physicalLayer.{u}
abbrev physicalToSyntax := physicalLayer.{u}.projection
abbrev PhysicalProcess.State (P : PhysicalProcess) := P.base.Token

/-- Conservation for any finite run, including runs starting away from equilibrium. -/
theorem PhysicalDynamics.charge_iterate {S : SyntacticSystem} {Quantity : Type v}
    (D : PhysicalDynamics S Quantity)
    (n : ℕ) (x : S.Token) : D.charge (D.step^[n] x) = D.charge x := by
  induction n generalizing x with
  | zero => rfl
  | succ n ih => exact (ih (D.step x)).trans (D.conserved x)

/-- The state map intertwines entire runs of the same duration. -/
theorem PhysicalProcess.map_iterate {P Q : PhysicalProcess} (f : P ⟶ Q) (n : ℕ) :
    Function.Semiconj (physicalToSyntax.map f) (P.detail.step^[n]) (Q.detail.step^[n]) :=
  f.property.1.iterate_right n

/-- Replenishment enables repair and sustains health. At an injured state the
same physical step can fail to reduce injury when the resource is withheld. -/
structure MetabolicOrganization (P : PhysicalProcess) where
  supplied : P.State → Bool
  exchange : Bool → P.State → P.State
  supplied_exchange : ∀ b s, supplied (exchange b s) = b
  injury : P.State → ℕ
  injury_exchange : ∀ b s, injury (exchange b s) = injury s
  repair_progress : ∀ s, supplied s = true → 0 < injury s → injury (P.detail.step s) < injury s
  healthy_cycle : ∀ s, injury s = 0 → injury (P.detail.step (exchange true s)) = 0
  supply_sensitive : ∃ s, 0 < injury s ∧ injury s ≤ injury (P.detail.step (exchange false s))
  ancestor : P.State → P.State → Prop
  ancestor_refl : ∀ s, ancestor s s
  ancestor_trans : ∀ {x y z}, ancestor x y → ancestor y z → ancestor x z
  ancestor_exchange : ∀ b s, ancestor s (exchange b s)
  ancestor_step : ∀ s, ancestor s (P.detail.step s)

theorem MetabolicOrganization.exists_injured {P : PhysicalProcess} (M : MetabolicOrganization P) :
    ∃ s, 0 < M.injury s := by
  obtain ⟨s, injured, _⟩ := M.supply_sensitive
  exact ⟨s, injured⟩

theorem MetabolicOrganization.realized {P : PhysicalProcess} (M : MetabolicOrganization P) :
    Nonempty P.State := M.exists_injured.nonempty

/-- Compatibility with the interface, injury scale, and lineage of an open system. -/
structure MetabolicTransport {P Q : PhysicalProcess} (A : MetabolicOrganization P)
    (B : MetabolicOrganization Q) (f : P ⟶ Q) : Prop where
  supply : ∀ s, B.supplied (f.val s) = A.supplied s
  exchange : ∀ b s, f.val (A.exchange b s) = B.exchange b (f.val s)
  injury : ∀ s, B.injury (f.val s) = A.injury s
  lineage : ∀ {s t}, A.ancestor s t → B.ancestor (f.val s) (f.val t)

abbrev metabolicLayer : LayerSignature PhysicalProcess.{u} where
  Fiber := MetabolicOrganization
  Preserves := MetabolicTransport
  identity _ := ⟨fun _ => rfl, fun _ _ => rfl, fun _ => rfl, fun h => h⟩
  compose := fun hf hg =>
    ⟨fun s => (hg.supply _).trans (hf.supply s),
     fun b s => (congrArg _ (hf.exchange b s)).trans (hg.exchange b _),
     fun s => (hg.injury _).trans (hf.injury s), fun h => hg.lineage (hf.lineage h)⟩

abbrev LivingOrganism := StructuredSystem metabolicLayer.{u}
abbrev lifeToPhysics := metabolicLayer.{u}.projection
abbrev lifeToSyntax := lifeToPhysics.{u} ⋙ physicalToSyntax
abbrev LivingOrganism.State (O : LivingOrganism) := O.base.State

/-- Replenish the reservoir, then allow one intrinsic transition. -/
def LivingOrganism.repairCycle (O : LivingOrganism) (s : O.State) : O.State :=
  O.base.detail.step (O.detail.exchange true s)

/-- The two resource interventions hold initial injury fixed and yield different outcomes. -/
theorem LivingOrganism.supply_changes_repair (O : LivingOrganism) :
    ∃ s, 0 < O.detail.injury s ∧ O.detail.injury (O.repairCycle s) < O.detail.injury s ∧
      O.detail.injury s ≤ O.detail.injury (O.base.detail.step (O.detail.exchange false s)) := by
  obtain ⟨s, injured, withheld⟩ := O.detail.supply_sensitive
  have before := O.detail.injury_exchange true s
  have progress := O.detail.repair_progress _ (O.detail.supplied_exchange true s) (before ▸ injured)
  exact ⟨s, injured, progress.trans_eq before, withheld⟩

/-- No stationary physical process admits a metabolic organization. -/
theorem no_metabolism_of_stationary {P : PhysicalProcess} (fixed : ∀ s, P.detail.step s = s) :
    ¬ Nonempty (MetabolicOrganization P) := by
  rintro ⟨M⟩
  obtain ⟨s, _, progress, _⟩ := (LivingOrganism.supply_changes_repair ⟨P, M⟩)
  change M.injury (P.detail.step (M.exchange true s)) < M.injury s at progress
  rw [fixed, M.injury_exchange] at progress
  exact (lt_irrefl _ progress)

/-- Directed repair reaches zero injury within the initial injury budget and stays
in the original lineage. No uniform rate of decrease beyond strict descent is assumed. -/
theorem LivingOrganism.reaches_repair (O : LivingOrganism) (s : O.State) :
    ∃ n ≤ O.detail.injury s, O.detail.injury (O.repairCycle^[n] s) = 0 ∧
      O.detail.ancestor s (O.repairCycle^[n] s) := by
  generalize hk : O.detail.injury s = k
  induction k using Nat.strong_induction_on generalizing s with
  | ind k ih =>
    by_cases hz : k = 0
    · exact ⟨0, Nat.zero_le _, hk.trans hz, O.detail.ancestor_refl s⟩
    · have hp : 0 < O.detail.injury (O.detail.exchange true s) := by
        rw [O.detail.injury_exchange, hk]
        exact Nat.pos_of_ne_zero hz
      have decrease := O.detail.repair_progress _ (O.detail.supplied_exchange true s) hp
      rw [O.detail.injury_exchange, hk] at decrease
      obtain ⟨n, hn, healthy, related⟩ := ih _ decrease (O.repairCycle s) rfl
      exact ⟨n + 1, Nat.succ_le_of_lt (lt_of_le_of_lt hn decrease), healthy,
        O.detail.ancestor_trans (O.detail.ancestor_trans (O.detail.ancestor_exchange true s)
          (O.detail.ancestor_step _)) related⟩

/-- After the initial injury budget, every further replenished cycle is healthy. -/
theorem LivingOrganism.healthy_after_budget (O : LivingOrganism) (s : O.State) (n : ℕ)
    (budget : O.detail.injury s ≤ n) : O.detail.injury (O.repairCycle^[n] s) = 0 := by
  obtain ⟨k, hk, recovered, _⟩ := O.reaches_repair s
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (hk.trans budget)
  clear budget
  induction m with
  | zero => exact recovered
  | succ m ih =>
    rw [Nat.add_succ, Function.iterate_succ_apply']
    exact O.detail.healthy_cycle _ ih

/-- A coarse first-person polarity attached to an embodied state. -/
inductive FeltValence where
  | aversive | neutral | attractive
  deriving DecidableEq

abbrev experientialLayer : LayerSignature LivingOrganism.{u} where
  Fiber O := O.State → FeltValence
  Preserves a b f := ∀ s, b ((lifeToSyntax.map f) s) = a s
  identity _ := fun _ => rfl
  compose := fun hf hg s => (hg _).trans (hf s)

abbrev ExperientialSubject := StructuredSystem experientialLayer.{u}
abbrev experienceToLife := experientialLayer.{u}.projection
abbrev experienceToPhysics := experienceToLife.{u} ⋙ lifeToPhysics
abbrev experienceToSyntax := experienceToLife.{u} ⋙ lifeToSyntax
abbrev ExperientialSubject.State (E : ExperientialSubject) := E.base.State

/-- An identification of stages of one bearer, a predicate of standing on those
stages, and directed commitments whose claimant and debtor survive a change of stage. -/
structure PersonalRelations (E : ExperientialSubject) where
  sameBearer : Setoid E.State
  continues_step : ∀ s, sameBearer.r s (E.base.base.detail.step s)
  continues_exchange : ∀ b s, sameBearer.r s (E.base.detail.exchange b s)
  standing : E.State → Prop
  standing_realized : ∃ s, standing s
  standing_congr : ∀ {s t}, sameBearer.r s t → (standing s ↔ standing t)
  owes : E.State → E.State → Prop
  parties : ∀ {s t}, owes s t → standing s ∧ standing t
  owes_congr : ∀ {s s' t t'}, sameBearer.r s s' → sameBearer.r t t' → (owes s t ↔ owes s' t')

/-- An actual undertaking between two distinct bearers with standing. -/
def PersonalRelations.HasInterpersonalCommitment {E : ExperientialSubject} (R : PersonalRelations E) :
    Prop := ∃ s t, R.owes s t ∧ ¬ R.sameBearer.r s t

/-- Numerical time can advance while the represented bearer persists. -/
theorem PersonalRelations.continues_run {E : ExperientialSubject} (R : PersonalRelations E)
    (n : ℕ) (s : E.State) : R.sameBearer.r s (E.base.base.detail.step^[n] s) := by
  induction n generalizing s with
  | zero => exact R.sameBearer.refl s
  | succ n ih => exact R.sameBearer.trans (R.continues_step s) (ih _)

/-- A fixed undertaking is well-defined even if its parties are observed at different times. -/
theorem PersonalRelations.obligation_along_runs {E : ExperientialSubject} (R : PersonalRelations E)
    (m n : ℕ) (s t : E.State) :
    R.owes (E.base.base.detail.step^[m] s) (E.base.base.detail.step^[n] t) ↔ R.owes s t :=
  (R.owes_congr (R.continues_run m s) (R.continues_run n t)).symm

/-- An interpersonal undertaking retains both its direction and its distinct parties over time. -/
theorem PersonalRelations.commitment_along_runs {E : ExperientialSubject} (R : PersonalRelations E)
    (h : R.HasInterpersonalCommitment) (m n : ℕ) :
    ∃ s t, let x := E.base.base.detail.step^[m] s
           let y := E.base.base.detail.step^[n] t
           R.owes x y ∧ ¬ R.sameBearer.r x y := by
  obtain ⟨s, t, owes, distinct⟩ := h
  exact ⟨s, t, (R.obligation_along_runs m n s t).mpr owes, fun same =>
    distinct (R.sameBearer.trans (R.continues_run m s)
      (R.sameBearer.trans same (R.sameBearer.symm (R.continues_run n t))))⟩

structure PersonalTransport {E F : ExperientialSubject} (A : PersonalRelations E)
    (B : PersonalRelations F) (f : E ⟶ F) : Prop where
  identity_rel : ∀ {s t}, A.sameBearer.r s t →
    B.sameBearer.r (experienceToSyntax.map f s) (experienceToSyntax.map f t)
  standing : ∀ {s}, A.standing s → B.standing (experienceToSyntax.map f s)
  fidelity : ∀ {s t}, A.owes s t → B.owes (experienceToSyntax.map f s) (experienceToSyntax.map f t)

abbrev personalLayer : LayerSignature ExperientialSubject.{u} where
  Fiber := PersonalRelations
  Preserves := PersonalTransport
  identity _ := ⟨fun h => h, fun h => h, fun h => h⟩
  compose := fun hf hg => ⟨fun h => hg.identity_rel (hf.identity_rel h),
    fun h => hg.standing (hf.standing h), fun h => hg.fidelity (hf.fidelity h)⟩

abbrev PersonalMoralBearer := StructuredSystem personalLayer.{u}
abbrev personToExperience := personalLayer.{u}.projection
abbrev personToLife := personToExperience.{u} ⋙ experienceToLife
abbrev personToPhysics := personToLife.{u} ⋙ lifeToPhysics
abbrev personToSyntax := personToPhysics.{u} ⋙ physicalToSyntax

abbrev physStates := physicalToSyntax.{u} ⋙ tokens
abbrev lifeStates := lifeToSyntax.{u} ⋙ tokens
abbrev personStages := personToSyntax.{u} ⋙ tokens

/-- Intrinsic evolution commutes with transport by every physical arrow. -/
def stepNat : physStates.{u} ⟶ physStates where
  app P := TypeCat.ofHom P.detail.step
  naturality _ _ f := ConcreteCategory.hom_ext _ _ (fun s => (f.property.1 s).symm)

/-- Repair commutes with transport because both resource exchange and evolution do. -/
def repairNat : lifeStates.{u} ⟶ lifeStates where
  app O := TypeCat.ofHom (LivingOrganism.repairCycle O)
  naturality X Y f := ConcreteCategory.hom_ext _ _ (fun s =>
    ((f.val.property.1 (X.detail.exchange true s)).trans
      (congrArg Y.base.detail.step (f.property.exchange true s))).symm)

/-- A personal arrow induces a map on the quotient by identity of bearer. -/
abbrev bearers : PersonalMoralBearer.{u} ⥤ Type u where
  obj A := Quotient A.detail.sameBearer
  map f := TypeCat.ofHom (Quotient.map (personToSyntax.map f) (fun _ _ h => f.property.identity_rel h))
  map_id A := by
    apply ConcreteCategory.hom_ext
    intro q
    induction q using Quotient.inductionOn with | _ s => rfl
  map_comp f g := by
    apply ConcreteCategory.hom_ext
    intro q
    induction q using Quotient.inductionOn with | _ s => rfl

/-- Passing from a stage to its bearer commutes with every personal arrow. -/
def toBearer : personStages.{u} ⟶ bearers where
  app A := TypeCat.ofHom (Quotient.mk A.detail.sameBearer)
  naturality _ _ _ := rfl

/-- Two admissible personal arrows are equal if they agree on every token. -/
theorem PersonalMoralBearer.ext_on_tokens {A B : PersonalMoralBearer} {f g : A ⟶ B}
    (agree : ∀ s, personToSyntax.map f s = personToSyntax.map g s) : f = g :=
  personToSyntax.map_injective (RelHom.ext agree)

/-- The lower behavior of any personal map transports physical trajectories and
preserves the initial charge throughout the target trajectory. -/
theorem PersonalMoralBearer.transport_run {A B : PersonalMoralBearer} (f : A ⟶ B)
    (n : ℕ) (s : A.base.State) :
    let P := personToPhysics.obj A
    let Q := personToPhysics.obj B
    let m := personToSyntax.map f
    m (P.detail.step^[n] s) = Q.detail.step^[n] (m s) ∧
      Q.detail.charge (Q.detail.step^[n] (m s)) = P.detail.charge s :=
  ⟨PhysicalProcess.map_iterate (personToPhysics.map f) n s,
    ((personToPhysics.obj B).detail.charge_iterate n _).trans ((personToPhysics.map f).property.2 s)⟩

/-- A bridge law specifies felt polarity as a function of available supply and injury. -/
abbrev experienceFromMetabolism (law : Bool → ℕ → FeltValence) :
    LivingOrganism.{u} ⥤ ExperientialSubject.{u} :=
  experientialLayer.realize (fun O s => law (O.detail.supplied s) (O.detail.injury s))
    (fun f s => congrArg₂ law (f.property.supply s) (f.property.injury s))

/-- A biological map lifts between two bridge laws exactly when the laws agree
on the pairs actually realized in its source. -/
theorem metabolic_valence_lift_iff {X Y : LivingOrganism} (f : X ⟶ Y)
    (a b : Bool → ℕ → FeltValence) :
    (∃ g : (experienceFromMetabolism a).obj X ⟶ (experienceFromMetabolism b).obj Y,
      experienceToLife.map g = f) ↔ ∀ s, a (X.detail.supplied s) (X.detail.injury s) =
        b (X.detail.supplied s) (X.detail.injury s) := by
  refine (experientialLayer.lift_iff (X := (experienceFromMetabolism a).obj X)
    (Y := (experienceFromMetabolism b).obj Y) f).trans ?_
  have transport (s : X.State) := congrArg₂ b (f.property.supply s) (f.property.injury s)
  exact ⟨fun h s => (h s).symm.trans (transport s),
    fun h s => (transport s).trans (h s).symm⟩

/-- On the full subcategory of realizations of a fixed law, including all their
isomorphic presentations, biological organization recovers the experienced profile. -/
noncomputable def metabolicExperienceEquivalence (law : Bool → ℕ → FeltValence) :
    LivingOrganism.{u} ≌ (experienceFromMetabolism.{u} law).EssImageSubcategory :=
  experientialLayer.realizationEquivalence _ (fun f s =>
    congrArg₂ law (f.property.supply s) (f.property.injury s))

/-- Forgetting a profile derived by a bridge law recovers every organism and map. -/
def experienceFromMetabolismSection (law : Bool → ℕ → FeltValence) :
    experienceFromMetabolism.{u} law ⋙ experienceToLife ≅ 𝟭 LivingOrganism :=
  experientialLayer.realizationSection _ (fun f s =>
    congrArg₂ law (f.property.supply s) (f.property.injury s))

/-- On subjects satisfying a fixed law, the concrete projection itself is an equivalence. -/
instance restrictedExperienceProjection_isEquivalence (law : Bool → ℕ → FeltValence) :
    ((experienceFromMetabolism.{u} law).essImage.ι ⋙ experienceToLife).IsEquivalence := by
  let F := experienceFromMetabolism.{u} law
  let P := F.essImage.ι ⋙ experienceToLife
  let : F.toEssImage.IsEquivalence := (metabolicExperienceEquivalence law).isEquivalence_functor
  let : (F.toEssImage ⋙ P).IsEquivalence :=
    Functor.isEquivalence_of_iso (F := 𝟭 LivingOrganism) (Iso.refl _)
  exact Functor.isEquivalence_of_comp_left F.toEssImage P

/-- Membership in the recoverable subcategory has a pointwise test on the subject itself. -/
theorem realizes_metabolic_law_iff (law : Bool → ℕ → FeltValence) (E : ExperientialSubject) :
    (experienceFromMetabolism law).essImage E ↔
      ∀ s, E.detail s = law (E.base.detail.supplied s) (E.base.detail.injury s) := by
  constructor
  · rintro ⟨X, ⟨e⟩⟩ s
    exact (e.inv.property s).symm.trans
      (congrArg₂ law (e.inv.val.property.supply s) (e.inv.val.property.injury s))
  · intro h
    exact ⟨E.base, ⟨{
      hom := ⟨𝟙 E.base, h⟩
      inv := ⟨𝟙 E.base, fun s => (h s).symm⟩
      hom_inv_id := Subtype.ext (Category.id_comp _)
      inv_hom_id := Subtype.ext (Category.id_comp _) }⟩⟩

/-- The joint observation supplied to a metabolic bridge law. -/
def LivingOrganism.metabolicObservation (O : LivingOrganism) (s : O.State) : Bool × ℕ :=
  (O.detail.supplied s, O.detail.injury s)

/-- A bridge law exists exactly when valence is constant on attained observation fibers. -/
theorem exists_metabolic_law_iff (E : ExperientialSubject) :
    (∃ law, (experienceFromMetabolism law).essImage E) ↔
      ∀ s t, E.base.metabolicObservation s = E.base.metabolicObservation t →
        E.detail s = E.detail t := by
  constructor
  · rintro ⟨law, mem⟩ s t h
    have agrees := (realizes_metabolic_law_iff law E).mp mem
    exact (agrees s).trans ((congrArg (Function.uncurry law) h).trans (agrees t).symm)
  · intro h
    classical
    obtain ⟨read, reads⟩ := (InformationAndCoding.readout_exists_iff _ _).mpr h
    let extend (p : Bool × ℕ) := if hp : p ∈ Set.range E.base.metabolicObservation then
      read ⟨p, hp⟩ else FeltValence.neutral
    refine ⟨Function.curry extend, (realizes_metabolic_law_iff _ E).mpr (fun s => ?_)⟩
    change E.detail s = extend (E.base.metabolicObservation s)
    simpa only [extend, dite_eq_left (Set.mem_range_self s)] using (reads s).symm

/-- The same test can be made using permutations preserving all the metabolic readings. -/
theorem exists_metabolic_law_iff_invariant (E : ExperientialSubject) :
    (∃ law, (experienceFromMetabolism law).essImage E) ↔
      ∀ (e : ModalAndOntology.ObservablePerm E.base.metabolicObservation) s,
        E.detail (e.val s) = E.detail s := by
  rw [exists_metabolic_law_iff]
  constructor
  · exact fun h e s => h _ _ (e.preserves s)
  · intro invariant s t same
    obtain ⟨e, rfl⟩ := (ModalAndOntology.exists_observablePerm_iff _ s t).mpr same
    exact (invariant e s).symm

/-- Two independently measurable causes of aversive valence. -/
def injuryValence (_ : Bool) (n : ℕ) : FeltValence := if n = 0 then .neutral else .aversive

def shortageValence (b : Bool) (_ : ℕ) : FeltValence := if b then .neutral else .aversive

/-- States distinguish a conserved quantity, biological generations, two lineages,
an environmental supply bit, and an unbounded injury count. -/
structure RepairState : Type u where
  charge : ℤ
  generation : ℕ
  branch : Bool
  supplied : Bool
  injury : ℕ
  deriving DecidableEq

namespace RepairState

/-- A stocked repair consumes one supply and removes one unit of positive injury. -/
def tick (s : RepairState) : RepairState :=
  if s.supplied && s.injury != 0 then { s with supplied := false, injury := s.injury - 1 } else s

theorem tick_charge (s : RepairState) : s.tick.charge = s.charge := by
  unfold tick
  split <;> rfl

def syntaxSystem : SyntacticSystem.{u} :=
  ⟨RepairState, fun x y => x.charge = y.charge⟩

def process : PhysicalProcess.{u} :=
  let dynamics : PhysicalDynamics syntaxSystem.{u} :=
    ⟨tick, fun s => (tick_charge s).symm, RepairState.charge, tick_charge⟩
  ⟨syntaxSystem, dynamics⟩

def sample (branch supplied : Bool) (injury : ℕ) : RepairState.{u} :=
  ⟨0, 0, branch, supplied, injury⟩

def organism : LivingOrganism.{u} where
  base := process
  detail :=
    { supplied := RepairState.supplied
      exchange := fun b s => { s with supplied := b }
      supplied_exchange := fun _ _ => rfl
      injury := RepairState.injury
      injury_exchange := fun _ _ => rfl
      repair_progress := by
        intro s supplied injured
        change (tick s).injury < s.injury
        simp [tick, supplied, Nat.ne_of_gt injured, Nat.sub_lt injured]
      healthy_cycle := by
        intro s healthy
        change (tick { s with supplied := true }).injury = 0
        simp [tick, healthy]
      supply_sensitive := ⟨sample false false 1, by decide, le_rfl⟩
      ancestor := fun x y => x.branch = y.branch ∧ x.generation ≤ y.generation
      ancestor_refl := fun _ => ⟨rfl, le_rfl⟩
      ancestor_trans := fun h k => ⟨h.1.trans k.1, h.2.trans k.2⟩
      ancestor_exchange := fun _ _ => ⟨rfl, le_rfl⟩
      ancestor_step := by
        intro s
        change s.branch = (tick s).branch ∧ s.generation ≤ (tick s).generation
        by_cases h : (s.supplied && s.injury != 0) = true <;> simp [tick, h] }

/-- Withholding supply leaves an injured system stationary for arbitrarily many steps. -/
theorem starvation_persists (n : ℕ) :
    tick^[n] (sample.{u} false false 2) = sample false false 2 :=
  Function.iterate_fixed rfl n

/-- The general repair bound is attained in this system for every initial injury. -/
theorem injury_after_cycles (n : ℕ) (s : RepairState.{u}) :
    (organism.repairCycle^[n] s).injury = s.injury - n := by
  have cycle (x : RepairState.{u}) : (organism.repairCycle x).injury = x.injury - 1 := by
    change (tick { x with supplied := true }).injury = x.injury - 1
    by_cases h : x.injury = 0 <;> simp [tick, h]
  induction n generalizing s with
  | zero => rfl
  | succ n ih =>
    calc
      _ = (organism.repairCycle s).injury - n := ih _
      _ = (s.injury - 1) - n := congrArg (· - n) (cycle s)
      _ = s.injury - (n + 1) := by rw [Nat.sub_sub, Nat.add_comm 1 n]

/-- A change of charge origin preserves the syntax of legal pairs and commutes
with the evolution. Its failure to preserve the measured charge obstructs a lift. -/
def shiftCharge : syntaxSystem.{u} ⟶ syntaxSystem.{u} :=
  ⟨fun s => { s with charge := s.charge + 1 }, fun h => congrArg (· + 1) h⟩

theorem shiftCharge_commutes : Function.Semiconj shiftCharge.{u} tick tick := by
  intro s
  change { tick s with charge := (tick s).charge + 1 } = tick { s with charge := s.charge + 1 }
  by_cases h : (s.supplied && s.injury != 0) = true <;> simp [tick, h]

theorem shiftCharge_has_no_physical_lift :
    ¬ ∃ f : process.{u} ⟶ process, physicalToSyntax.map f = shiftCharge := by
  intro h
  have bad := ((physicalLayer.lift_iff (X := process) (Y := process) _).mp h).2
    (sample false false 0)
  exact (by decide : ¬ (0 + 1 : ℤ) = 0) bad

/-- Returning a healthy, empty reservoir is a physical endomorphism. It erases the
effect of supplying a reservoir and cannot be a map of open organisms. -/
def resetReservoir : process.{u} ⟶ process := by
  let r : syntaxSystem ⟶ syntaxSystem :=
    ⟨fun s => { s with supplied := false, injury := 0 }, fun h => h⟩
  refine ⟨r, ?_, fun _ => rfl⟩
  intro s
  change { tick s with supplied := false, injury := 0 } =
    tick { s with supplied := false, injury := 0 }
  by_cases h : (s.supplied && s.injury != 0) = true <;> simp [tick, h]

theorem resetReservoir_has_no_metabolic_lift :
    ¬ ∃ f : organism.{u} ⟶ organism, lifeToPhysics.map f = resetReservoir := by
  intro h
  exact Bool.false_ne_true (((metabolicLayer.lift_iff (X := organism) (Y := organism) _).mp h).supply
    (sample false true 0))

abbrev injurySubject : ExperientialSubject.{u} := (experienceFromMetabolism injuryValence).obj organism
abbrev shortageSubject : ExperientialSubject.{u} :=
  (experienceFromMetabolism shortageValence).obj organism

/-- A branch-sensitive profile separates states with identical supply and injury. -/
def branchSubject : ExperientialSubject.{u} :=
  ⟨organism, fun s => if s.branch then .attractive else .neutral⟩

theorem branchSubject_outside_every_metabolic_law :
    ¬ ∃ law, (experienceFromMetabolism law).essImage branchSubject.{u} := by
  intro h
  have same := (exists_metabolic_law_iff _).mp h (sample false true 1) (sample true true 1) rfl
  exact (by decide : FeltValence.neutral ≠ .attractive) same

/-- Both subjects realize exactly the same polarities; the diagnostic difference
is the dependence of a polarity on the embodied state. -/
theorem same_valence_range : Set.range injurySubject.{u}.detail = Set.range shortageSubject.detail := by
  ext v
  constructor
  · rintro ⟨s, rfl⟩
    by_cases h : s.injury = 0
    · exact ⟨sample false true 0, show FeltValence.neutral = injuryValence s.supplied s.injury by
        simp [injuryValence, h]⟩
    · exact ⟨sample false false 1, show FeltValence.aversive = injuryValence s.supplied s.injury by
        simp [injuryValence, h]⟩
  · rintro ⟨s, rfl⟩
    cases h : s.supplied with
    | false => exact ⟨sample false false 1, show FeltValence.aversive = shortageValence s.supplied s.injury by
        simp [shortageValence, h]⟩
    | true => exact ⟨sample false true 0, show FeltValence.neutral = shortageValence s.supplied s.injury by
        simp [shortageValence, h]⟩

/-- A single map between two realizations identifies their laws on every
observable pair because this organism realizes every supply and injury pair. -/
theorem bridge_laws_equal_of_map {a b : Bool → ℕ → FeltValence}
    (f : (experienceFromMetabolism a).obj organism.{u} ⟶ (experienceFromMetabolism b).obj organism) :
    a = b := by
  funext supplied injury
  exact (metabolic_valence_lift_iff f.val a b).mp ⟨f, rfl⟩ (sample false supplied injury)

/-- The injury and shortage laws both realize neutral and aversive states. They disagree
on a stocked but injured state, even after any admissible change of coordinates. -/
theorem injury_shortage_no_map : ¬ Nonempty (injurySubject.{u} ⟶ shortageSubject) := by
  rintro ⟨f⟩
  have h := congrFun (congrFun (bridge_laws_equal_of_map f) true) 1
  exact (by decide : FeltValence.aversive ≠ .neutral) h

/-- On this organism every supply and injury pair occurs. Isomorphism between
realizations therefore identifies the entire bridge law, even allowing state relabeling. -/
theorem bridge_laws_classified (a b : Bool → ℕ → FeltValence) :
    Nonempty ((experienceFromMetabolism a).obj organism.{u} ≅
      (experienceFromMetabolism b).obj organism) ↔ a = b := by
  constructor
  · rintro ⟨e⟩
    exact bridge_laws_equal_of_map e.hom
  · rintro rfl
    exact ⟨Iso.refl _⟩

/-- An individual is indexed by lineage and generation. A directed relation on
lineages specifies which commitments the persons actually undertake. -/
def commitmentNetwork (bond : Bool → Bool → Prop) : PersonalMoralBearer.{u} where
  base := injurySubject
  detail :=
    { sameBearer := Setoid.ker (fun s : RepairState => (s.branch, s.generation))
      continues_step := by
        intro s
        change (s.branch, s.generation) = ((tick s).branch, (tick s).generation)
        by_cases h : (s.supplied && s.injury != 0) = true <;> simp [tick, h]
      continues_exchange := fun _ _ => rfl
      standing := fun _ => True
      standing_realized := ⟨sample false false 0, trivial⟩
      standing_congr := fun _ => Iff.rfl
      owes := fun x y => bond x.branch y.branch
      parties := fun _ => ⟨trivial, trivial⟩
      owes_congr := by
        intro x x' y y' hx hy
        exact iff_of_eq (congrArg₂ bond (congrArg Prod.fst hx) (congrArg Prod.fst hy)) }

abbrev reciprocalCommunity : PersonalMoralBearer.{u} := commitmentNetwork (· ≠ ·)
abbrev unilateralCommunity : PersonalMoralBearer.{u} :=
  commitmentNetwork (fun x y => x = false ∧ y = true)

/-- Both sample communities contain a directed undertaking between different bearers. -/
theorem witnessed_communities :
    reciprocalCommunity.{u}.detail.HasInterpersonalCommitment ∧
      unilateralCommunity.{u}.detail.HasInterpersonalCommitment := by
  let s := sample.{u} false false 0
  let t := sample.{u} true false 0
  have distinct : (s.branch, s.generation) ≠ (t.branch, t.generation) :=
    fun h => Bool.false_ne_true (congrArg Prod.fst h)
  exact ⟨⟨s, t, Bool.false_ne_true, distinct⟩, ⟨s, t, ⟨rfl, rfl⟩, distinct⟩⟩

/-- The same stages can have standing with no current undertaking. -/
theorem standing_without_commitment :
    ∃ A : PersonalMoralBearer.{u}, (∀ s, A.detail.standing s) ∧
      ¬ A.detail.HasInterpersonalCommitment :=
  ⟨commitmentNetwork (fun _ _ => False), fun _ => trivial, fun ⟨_, _, owes, _⟩ => owes⟩

/-- Adding the reverse undertaking preserves every existing commitment. -/
def acknowledgeReciprocity : unilateralCommunity.{u} ⟶ reciprocalCommunity := by
  refine ⟨𝟙 injurySubject, fun h => h, fun h => h, ?_⟩
  intro s t h
  change s.branch ≠ t.branch
  obtain ⟨hs, ht⟩ := h
  rw [hs, ht]
  decide

/-- Two opposite arrows of obligation cannot both land in a one-way network. -/
theorem reciprocal_unilateral_no_map :
    ¬ Nonempty (reciprocalCommunity.{u} ⟶ unilateralCommunity) := by
  rintro ⟨f⟩
  let x := sample.{u} false false 0
  let y := sample.{u} true false 0
  have xy := f.property.fidelity (s := x) (t := y) (by decide : false ≠ true)
  have yx := f.property.fidelity (s := y) (t := x) (by decide : true ≠ false)
  exact Bool.false_ne_true (xy.1.symm.trans yx.2)

/-- The identity state map can look reversible after projection while the
addition of a reciprocal commitment has no inverse preserving the undertakings. -/
theorem acknowledgeReciprocity_invertible_after_projection :
    IsIso (personToExperience.map acknowledgeReciprocity.{u}) ∧ ¬ IsIso acknowledgeReciprocity.{u} :=
  ⟨inferInstanceAs (IsIso (𝟙 injurySubject)), fun _ =>
    reciprocal_unilateral_no_map ⟨inv acknowledgeReciprocity⟩⟩

end RepairState

/-- An interpretation assigns truth conditions to tokens at each external circumstance. -/
abbrev semanticLayer (World : Type w) : LayerSignature SyntacticSystem.{u} where
  Fiber S := World → S.Token → Prop
  Preserves I J f := ∀ w t, J w (f t) ↔ I w t
  identity _ := fun _ _ => Iff.rfl
  compose := fun hf hg w t => (hg w _).trans (hf w t)

abbrev InterpretedLanguage (World : Type w) := StructuredSystem (semanticLayer.{u,w} World)
abbrev meaningToSyntax (World : Type w) := (semanticLayer.{u,w} World).projection

namespace InterpretedLanguage

variable {World : Type w} (I : InterpretedLanguage.{u,w} World) {T : SyntacticSystem.{u}}

/-- Transport the interpretation along a change of token coordinates. -/
abbrev recode (e : I.base ≅ T) : InterpretedLanguage World := ⟨T, fun w t => I.detail w (e.inv t)⟩

/-- Every invertible recoding has a semantic lift to the transported interpretation. -/
def translation (e : I.base ≅ T) : I ≅ I.recode e where
  hom := ⟨e.hom, fun w t => by
    change I.detail w (e.inv (e.hom t)) ↔ I.detail w t
    exact iff_of_eq (congrArg (I.detail w) (congrArg (fun f : I.base ⟶ I.base => f t) e.hom_inv_id))⟩
  inv := ⟨e.inv, fun _ _ => Iff.rfl⟩
  hom_inv_id := Subtype.ext e.hom_inv_id
  inv_hom_id := Subtype.ext e.inv_hom_id

open InformationAndCoding

/-- Probability that a world and report drawn jointly satisfy the interpretation. -/
noncomputable def truthMass [Fintype World] [Fintype I.base.Token]
    (j : Source (World × I.base.Token)) : ℝ :=
  satisfactionMass (fun t => {w | I.detail w t}) j.mass

/-- Pushing the report distribution and its interpretation along the same syntactic
isomorphism preserves truth mass for every normalized joint source. -/
theorem truthMass_recode [Fintype World] [Fintype I.base.Token] [Fintype T.Token]
    (e : I.base ≅ T) (j : Source (World × I.base.Token)) :
    (I.recode e).truthMass (j.map ((Equiv.refl World).prodCongr (tokens.mapIso e).toEquiv)) =
      I.truthMass j := by
  let f := (tokens.mapIso e).toEquiv
  let p := (Equiv.refl World).prodCongr f
  have mass : Source.mass (j.map p) = relabelJoint (Equiv.refl World) f j.mass :=
    funext (fun z => Finsupp.mapDomain_equiv_apply j.weights z)
  unfold truthMass
  rw [mass]
  exact satisfactionMass_relabel (Equiv.refl World) f (fun t => {w | I.detail w t}) j.mass

end InterpretedLanguage

/-- Two alternating signals encode reports about a binary condition. -/
abbrev alternatingSignals : SyntacticSystem := ⟨Bool, (· ≠ ·)⟩

def signalReversal : alternatingSignals ≅ alternatingSignals := by
  let swap : alternatingSignals ⟶ alternatingSignals :=
    ⟨Bool.not, fun {a b} h e =>
      h ((Bool.not_not a).symm.trans ((congrArg Bool.not e).trans (Bool.not_not b)))⟩
  exact ⟨swap, swap, RelHom.ext (fun b => Bool.not_not b), RelHom.ext (fun b => Bool.not_not b)⟩

abbrev conditionReport : InterpretedLanguage Bool := ⟨alternatingSignals, fun actual token => token = actual⟩

/-- At a fixed interpretation reversal changes a true report into a false one. -/
theorem signalReversal_has_no_semantic_lift :
    ¬ ∃ f : conditionReport ⟶ conditionReport, (meaningToSyntax Bool).map f = signalReversal.hom := by
  intro lifts
  have truth := ((semanticLayer Bool).lift_iff (X := conditionReport) (Y := conditionReport) _).mp lifts
  exact Bool.false_ne_true ((truth false false).mpr rfl).symm

/-- Changing the decoder together with the signal gives an invertible, truthful translation. -/
def reverseCodeTranslation : conditionReport ≅ conditionReport.recode signalReversal :=
  conditionReport.translation signalReversal

section BinaryReports

open InformationAndCoding

theorem conditionReport_truthMass (j : Source (Bool × Bool)) :
    conditionReport.truthMass j = agreementMass id j.mass := by
  rw [agreementMass_eq_satisfactionMass]
  apply congrArg (fun A : Bool → Set Bool => satisfactionMass A j.mass)
  ext t w
  exact eq_comm

/-- A fair copy channel and its signal reversal both convey one bit. At the fixed
reading their truth masses are one and zero. Transporting the reading restores one. -/
theorem copy_and_reversed_reports :
    let statistics (j : Source (Bool × Bool)) :=
      (entropy Finset.univ (secondMarginal j.mass), mutualInformation j.mass)
    ∃ copy flipped : Source (Bool × Bool), statistics copy = (1, 1) ∧ statistics flipped = (1, 1) ∧
      conditionReport.truthMass copy = 1 ∧ conditionReport.truthMass flipped = 0 ∧
      (conditionReport.recode signalReversal).truthMass flipped = 1 := by
  let copy := bscLaw (Source.ofMass fairBit fairBit_isProbabilityOn) ⟨0, by constructor <;> norm_num⟩
  let p := (Equiv.refl Bool).prodCongr Equiv.boolNot
  let flipped : Source (Bool × Bool) := copy.map p
  have hcopy : copy.mass = bscJoint fairBit 0 := by simp [copy]
  have hflip : flipped.mass = bscJoint fairBit 1 := by
    calc
      _ = relabelJoint (Equiv.refl Bool) Equiv.boolNot copy.mass :=
        funext (fun z => Finsupp.mapDomain_equiv_apply copy.weights z)
      _ = _ := by rw [hcopy, relabel_output_not_fair_bscJoint, sub_zero]
  have restored : (conditionReport.recode signalReversal).truthMass flipped = conditionReport.truthMass copy :=
    conditionReport.truthMass_recode signalReversal copy
  refine ⟨copy, flipped, ?_⟩
  simp only [restored, conditionReport_truthMass, hcopy, hflip, secondMarginal_fair_bscJoint,
    entropy_fairBit, mutualInformation_fair_bscJoint, agreementMass_fair_bscJoint]
  norm_num [binaryEntropy]

/-- Even together, output entropy and mutual information fail to determine the
truth mass of a fixed binary interpretation on normalized joint sources. -/
theorem no_truthMass_from_information :
    ¬ ∃ read : ℝ → ℝ → ℝ, ∀ j : Source (Bool × Bool),
      read (entropy Finset.univ (secondMarginal j.mass)) (mutualInformation j.mass) =
        conditionReport.truthMass j := by
  rintro ⟨read, h⟩
  apply no_agreementMass_from_information
  refine ⟨read, fun j hj => ?_⟩
  simpa only [Source.mass_ofMass] using
    (h (Source.ofMass j hj)).trans (conditionReport_truthMass (Source.ofMass j hj))

end BinaryReports

/-- Isomorphic projections of nonisomorphic objects, allowing a change of coordinates below. -/
def IsoCollision {C D : Type*} [Category C] [Category D] (F : C ⥤ D) : Prop :=
  ∃ X Y : C, Nonempty (F.obj X ≅ F.obj Y) ∧ ¬ Nonempty (X ≅ Y)

theorem IsoCollision.not_equivalence {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (collision : IsoCollision F) : ¬ F.IsEquivalence := by
  intro equiv
  obtain ⟨X, Y, ⟨i⟩, separated⟩ := collision
  exact separated ⟨F.preimageIso i⟩

/-- A lower isomorphism has a forward arrow that fullness would have to lift. -/
theorem not_full_of_iso_noMap {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    {X Y : C} (i : F.obj X ≅ F.obj Y) (noMap : ¬ Nonempty (X ⟶ Y)) : ¬ F.Full := by
  intro full
  obtain ⟨f, _⟩ := full.map_surjective i.hom
  exact noMap ⟨f⟩

/-- Two systems in exactly the same projection fiber with an empty forward hom-set. -/
structure FiberSeparation {C D : Type*} [Category C] [Category D]
    (F : C ⥤ D) (X Y : C) : Prop where
  sameProjection : F.obj X = F.obj Y
  noMap : ¬ Nonempty (X ⟶ Y)

namespace FiberSeparation

variable {C D E : Type*} [Category C] [Category D] [Category E]
  {F : C ⥤ D} {X Y : C} (h : FiberSeparation F X Y)

include h

theorem not_isomorphic : ¬ Nonempty (X ≅ Y) := fun ⟨i⟩ => h.noMap ⟨i.hom⟩

theorem isoCollision : IsoCollision F :=
  ⟨X, Y, ⟨eqToIso h.sameProjection⟩, h.not_isomorphic⟩

/-- The projection does not determine the isomorphism class of its source. -/
theorem not_essentially_injective :
    ¬ ∀ A B, Nonempty (F.obj A ≅ F.obj B) → Nonempty (A ≅ B) :=
  fun recover => h.not_isomorphic (recover X Y ⟨eqToIso h.sameProjection⟩)

/-- Further forgetting cannot restore distinctions already lost. -/
theorem postcompose (G : D ⥤ E) : FiberSeparation (F ⋙ G) X Y :=
  ⟨congrArg G.obj h.sameProjection, h.noMap⟩

theorem not_full : ¬ F.Full := not_full_of_iso_noMap (eqToIso h.sameProjection) h.noMap

/-- Even an arbitrary object assignment cannot recover every source up to isomorphism. -/
theorem no_reconstruction (decode : D → C) :
    ¬ ∀ A, Nonempty (A ≅ decode (F.obj A)) := by
  intro reconstruct
  obtain ⟨i⟩ := reconstruct X
  obtain ⟨j⟩ := reconstruct Y
  exact h.noMap ⟨i.hom ≫ eqToHom (congrArg decode h.sameProjection) ≫ j.inv⟩

end FiberSeparation

open RepairState

/-- If the target evolution fixes every state, so does the isomorphic source evolution. -/
theorem PhysicalProcess.stationary_of_iso {P Q : PhysicalProcess} (e : P ≅ Q)
    (fixed : ∀ t, Q.detail.step t = t) (s : P.State) : P.detail.step s = s :=
  (physStates.mapIso e).toEquiv.injective ((e.hom.property.1 s).trans (fixed _))

/-- A stocked injured state moves, though the same formation relation admits stationary dynamics. -/
theorem physical_syntax_collision : IsoCollision physicalToSyntax.{u} := by
  let stationary : PhysicalProcess.{u} :=
    ⟨syntaxSystem, ⟨id, fun _ => rfl, RepairState.charge, fun _ => rfl⟩⟩
  refine ⟨process, stationary, ⟨Iso.refl _⟩, ?_⟩
  rintro ⟨e⟩
  have fixed := PhysicalProcess.stationary_of_iso e (fun _ => rfl) (sample false true 1)
  exact Nat.zero_ne_one (congrArg RepairState.injury fixed)

/-- Isomorphisms of organisms reflect symmetry of the ancestry relation. -/
theorem LivingOrganism.symmetric_ancestry_of_iso {X Y : LivingOrganism} (e : X ≅ Y)
    (reverse : ∀ {s t}, Y.detail.ancestor s t → Y.detail.ancestor t s)
    {s t} (h : X.detail.ancestor s t) : X.detail.ancestor t s := by
  let q := (lifeStates.mapIso e).toEquiv
  have back := e.inv.property.lineage (reverse (e.hom.property.lineage h))
  change X.detail.ancestor (q.symm (q t)) (q.symm (q s)) at back
  simpa only [Equiv.symm_apply_apply] using back

/-- Directed ancestry and shared lineage live over the same repair dynamics.
Only the former distinguishes a later generation from an earlier one. -/
theorem metabolic_physics_collision : IsoCollision lifeToPhysics.{u} := by
  let clan : LivingOrganism.{u} := ⟨process, { organism.detail with
    ancestor := fun x y => x.branch = y.branch
    ancestor_refl := fun _ => rfl
    ancestor_trans := Eq.trans
    ancestor_exchange := fun _ _ => rfl
    ancestor_step := fun s => (organism.detail.ancestor_step s).1 }⟩
  refine ⟨organism, clan, ⟨Iso.refl _⟩, ?_⟩
  rintro ⟨e⟩
  let x := sample.{u} false false 0
  let y := { x with generation := 1 }
  have earlier : organism.detail.ancestor x y := ⟨rfl, Nat.zero_le _⟩
  have later := LivingOrganism.symmetric_ancestry_of_iso e (fun h => Eq.symm h) earlier
  exact Nat.not_succ_le_zero 0 later.2

theorem experiential_fiber_separation :
    FiberSeparation experienceToLife injurySubject.{u} shortageSubject :=
  ⟨rfl, injury_shortage_no_map⟩

theorem personal_fiber_separation :
    FiberSeparation personToExperience reciprocalCommunity.{u} unilateralCommunity :=
  ⟨rfl, reciprocal_unilateral_no_map⟩

theorem experiential_syntax_separation :
    FiberSeparation experienceToSyntax injurySubject.{u} shortageSubject :=
  experiential_fiber_separation.postcompose lifeToSyntax

theorem personal_syntax_separation :
    FiberSeparation personToSyntax reciprocalCommunity.{u} unilateralCommunity :=
  personal_fiber_separation.postcompose experienceToSyntax

theorem physicalToSyntax_not_full : ¬ physicalToSyntax.{u}.Full :=
  fun h => shiftCharge_has_no_physical_lift (h.map_surjective (X := process) (Y := process) shiftCharge)

theorem lifeToPhysics_not_full : ¬ lifeToPhysics.{u}.Full :=
  fun h => resetReservoir_has_no_metabolic_lift (h.map_surjective (X := organism) (Y := organism) _)

theorem experienceToLife_not_full : ¬ experienceToLife.{u}.Full := experiential_fiber_separation.not_full

theorem personToExperience_not_full : ¬ personToExperience.{u}.Full := personal_fiber_separation.not_full

theorem personToSyntax_not_full : ¬ personToSyntax.{u}.Full := personal_syntax_separation.not_full

theorem experienceToSyntax_not_full : ¬ experienceToSyntax.{u}.Full := experiential_syntax_separation.not_full

theorem meaningToSyntax_not_full : ¬ (meaningToSyntax.{0,0} Bool).Full :=
  fun h => signalReversal_has_no_semantic_lift (h.map_surjective (X := conditionReport) (Y := conditionReport) _)

/-- With a world to interpret, two readings of a single token can have an empty hom-set. -/
theorem semantic_fiber_separation {World : Type w} (world : World) :
    ∃ X Y : InterpretedLanguage.{u,w} World, FiberSeparation (meaningToSyntax World) X Y := by
  let S : SyntacticSystem.{u} := ⟨PUnit, Eq⟩
  let X : InterpretedLanguage World := ⟨S, fun _ _ => True⟩
  let Y : InterpretedLanguage World := ⟨S, fun _ _ => False⟩
  refine ⟨X, Y, rfl, ?_⟩
  rintro ⟨f⟩
  exact (f.property world PUnit.unit).mpr trivial

/-- Every syntactic map lifts between arbitrary interpretations exactly when there are no worlds. -/
theorem meaningToSyntax_full_iff (World : Type w) :
    (meaningToSyntax.{u,w} World).Full ↔ IsEmpty World := by
  constructor
  · intro full
    refine ⟨fun world => ?_⟩
    obtain ⟨_, _, separation⟩ := semantic_fiber_separation.{u,w} world
    exact separation.not_full full
  · intro empty
    exact ⟨fun f => ⟨⟨f, fun w => (empty.false w).elim⟩, rfl⟩⟩

/-- Non-fullness excludes even a naturally isomorphic presentation by a bundled equivalence. -/
theorem no_equivalence_realizes {C D : Type*} [Category C] [Category D] {F : C ⥤ D}
    (obstruction : ¬ F.Full) (e : C ≌ D) : ¬ Nonempty (e.functor ≅ F) :=
  fun ⟨i⟩ => obstruction (Functor.Full.of_iso i)

/-! Each non-equivalence corollary exhibits a distinction between isomorphism classes. -/

theorem physicalToSyntax_not_equivalence : ¬ physicalToSyntax.{u}.IsEquivalence :=
  physical_syntax_collision.not_equivalence

theorem lifeToPhysics_not_equivalence : ¬ lifeToPhysics.{u}.IsEquivalence :=
  metabolic_physics_collision.not_equivalence

theorem experienceToLife_not_equivalence : ¬ experienceToLife.{u}.IsEquivalence :=
  experiential_fiber_separation.isoCollision.not_equivalence

theorem personToExperience_not_equivalence : ¬ personToExperience.{u}.IsEquivalence :=
  personal_fiber_separation.isoCollision.not_equivalence

theorem personToSyntax_not_equivalence : ¬ personToSyntax.{u}.IsEquivalence :=
  personal_syntax_separation.isoCollision.not_equivalence

theorem experienceToSyntax_not_equivalence : ¬ experienceToSyntax.{u}.IsEquivalence :=
  experiential_syntax_separation.isoCollision.not_equivalence

theorem meaningToSyntax_not_equivalence : ¬ (meaningToSyntax.{0,0} Bool).IsEquivalence := by
  obtain ⟨_, _, separation⟩ := semantic_fiber_separation.{0,0} false
  exact separation.isoCollision.not_equivalence

end DDF.Reality.LayeredCategories
