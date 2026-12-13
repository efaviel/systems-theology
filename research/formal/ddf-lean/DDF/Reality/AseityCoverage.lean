import DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling

/-!
# The recursive aseity law on arbitrary grounding orders

The modal box ranges over all nonempty paths. This makes a fixed point rigid
even if some paths are infinite, some beings are absent, or cycles occur.
A single presence predicate, all predicates closed under grounding, and all
predicates without restriction give three different existence tests.

Grounding unity is a separate question. Root coverage and confluence let us
answer it without well-foundedness. The alternating example shows exactly
why the usual local joining test alone loses force here.
-/

namespace DDF.Reality.AseityCoverage

open Relation
open DDF.Rivals.ClassicalThomisticSimplicity
open DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDimensionHomologyAndGroundingGL
open DDF.UnifiedReality.MetaphysicsAndTheology.FourPillarsAndSharedBudgetCoupling
  (GroundingLink GroundingConnected GroundingLocalJoin)

variable {B P : Type*} (G : GroundOrder B P)

/-- One evaluation of the recursive law. -/
def step (S : B → Prop) (x : B) : Prop :=
  G.present x ∧ ∀ y, groundAccess G x y → ¬ S y

def Solves (S : B → Prop) : Prop := ∀ x, S x ↔ step G S x

/-- The same equation in the existing DDF modal semantics.
Atom zero carries the unknown predicate and atom one carries presence. -/
theorem solves_iff_modal (S : B → Prop) :
    Solves G S ↔ ∀ x, S x ↔ ModalFormula.satisfies (groundAccess G)
      (Function.update (fun _ : ℕ => {z | G.present z}) 0 {z | S z}) x
      (ModalFormula.and (.var 1) (.box (ModalFormula.neg (.var 0)))) := by
  simp only [Solves, step, ModalFormula.satisfies_and, ModalFormula.satisfies_var,
    ModalFormula.satisfies_box, ModalFormula.satisfies_neg, Function.update_self,
    Function.update_of_ne (by decide : (1 : ℕ) ≠ 0), Set.mem_ofPred_eq]

/-- A present point with no present strict ancestor. Paths may cross absent points. -/
def PresentMinimum : B → Prop := step G G.present

/-- Every present point has a present minimum in its reflexive ancestor cone. -/
def PresentCoverage : Prop :=
  ∀ x, G.present x → ∃ r, PresentMinimum G r ∧ ReflTransGen G.prior r x

/-- DDF's stronger coverage by absolutely ungrounded present roots. -/
def Covers : Prop :=
  ∀ x, G.present x → (∃ y, G.prior y x) → ∃ r, groundAccess G x r ∧ Aseity G r

/-- Each present dependent has some present ancestor along a nonempty path. -/
def DetectsDependence : Prop :=
  ∀ x, G.present x → (∃ y, G.prior y x) → ∃ r, groundAccess G x r ∧ G.present r

/-- Transitivity forces every solution to equal the same predicate. -/
theorem solution_eq_minimum {S : B → Prop} (h : Solves G S) : S = PresentMinimum G := by
  funext x
  apply propext
  constructor
  · intro sx
    obtain ⟨px, below⟩ := (h x).mp sx
    refine ⟨px, fun y xy py => below y xy ((h y).mpr ⟨py, ?_⟩)⟩
    exact fun z yz => below z (groundAccess_trans G x y z xy yz)
  · intro hx
    exact (h x).mpr ⟨hx.1, fun y xy sy => hx.2 y xy ((h y).mp sy).1⟩

theorem unique {S T : B → Prop} (hs : Solves G S) (ht : Solves G T) : S = T :=
  (solution_eq_minimum G hs).trans (solution_eq_minimum G ht).symm

/-- Without any preservation hypothesis the existence test uses present minima. -/
theorem solvable_iff : (∃ S, Solves G S) ↔ PresentCoverage G := by
  constructor
  · rintro ⟨S, h⟩ x hx
    rw [solution_eq_minimum G h] at h
    by_cases found : ∃ y, groundAccess G x y ∧ PresentMinimum G y
    · obtain ⟨y, xy, hy⟩ := found
      exact ⟨y, hy, TransGen.to_reflTransGen xy⟩
    · exact ⟨x, (h x).mpr ⟨hx, fun y xy hy => found ⟨y, xy, hy⟩⟩, .refl⟩
  · intro cover
    refine ⟨PresentMinimum G, fun x => ⟨fun h => ⟨h.1, fun y xy hy => h.2 y xy hy.1⟩, ?_⟩⟩
    rintro ⟨px, below⟩
    refine ⟨px, fun y xy py => ?_⟩
    obtain ⟨r, hr, ry⟩ := cover y py
    exact below r (TransGen.trans_right ry xy) hr

theorem unique_iff : (∃! S, Solves G S) ↔ PresentCoverage G := by
  rw [← solvable_iff]
  exact ⟨ExistsUnique.exists, fun ⟨S, h⟩ => ⟨S, h, fun _ k => unique G k h⟩⟩

/-- This is the exact extra hypothesis for identifying present minima with aseity. -/
theorem minimum_eq_aseity_iff : PresentMinimum G = Aseity G ↔ DetectsDependence G := by
  constructor
  · intro eq x px dep
    by_contra none
    have h : PresentMinimum G x := ⟨px, fun r xr pr => none ⟨r, xr, pr⟩⟩
    rw [eq] at h
    obtain ⟨y, edge⟩ := dep
    exact h.2 y edge
  · intro detect
    funext x
    apply propext
    constructor
    · rintro ⟨px, below⟩
      refine ⟨px, fun y edge => ?_⟩
      obtain ⟨r, path, pr⟩ := detect x px ⟨y, edge⟩
      exact below r path pr
    · rintro ⟨px, root⟩
      refine ⟨px, fun y path _ => ?_⟩
      obtain ⟨z, _, edge⟩ := TransGen.tail'_iff.mp path
      exact root z edge

theorem detects_of_back (back : ∀ {a b}, G.prior a b → G.present b → G.present a) :
    DetectsDependence G := by
  rintro x px ⟨y, edge⟩
  exact ⟨y, .single edge, back edge px⟩

theorem identifies (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    {S : B → Prop} (h : Solves G S) : S = Aseity G :=
  (solution_eq_minimum G h).trans ((minimum_eq_aseity_iff G).mpr (detects_of_back G back))

/-- No side condition is needed to test the proposed solution itself. -/
theorem aseity_solves_iff : Solves G (Aseity G) ↔ Covers G := by
  constructor
  · rintro h x px ⟨y, edge⟩
    by_contra none
    exact ((h x).mpr ⟨px, fun r xr ar => none ⟨r, xr, ar⟩⟩).2 y edge
  · intro cover x
    constructor
    · rintro ⟨px, root⟩
      refine ⟨px, fun _ path _ => ?_⟩
      obtain ⟨z, _, edge⟩ := TransGen.tail'_iff.mp path
      exact root z edge
    · rintro ⟨px, below⟩
      refine ⟨px, fun y edge => ?_⟩
      obtain ⟨r, path, hr⟩ := cover x px ⟨y, edge⟩
      exact below r path hr

theorem covers_iff : Covers G ↔ (∃! S, Solves G S) ∧ DetectsDependence G := by
  rw [← aseity_solves_iff, ← minimum_eq_aseity_iff]
  constructor
  · exact fun h => ⟨⟨Aseity G, h, fun _ k => unique G k h⟩, (solution_eq_minimum G h).symm⟩
  · rintro ⟨⟨S, h, _⟩, eq⟩
    rwa [solution_eq_minimum G h, eq] at h

/-- The original fixed-point characterization under backward presence. -/
theorem fixed_iff (back : ∀ {a b}, G.prior a b → G.present b → G.present a) :
    (∃! S, Solves G S) ↔ Covers G := by
  rw [covers_iff, and_iff_left (detects_of_back G back)]

theorem covers_iff_locate : Covers G ↔
    ∀ x, G.present x → ∃ r, Aseity G r ∧ ReflTransGen G.prior r x := by
  constructor
  · intro cover x hx
    by_cases dep : ∃ y, G.prior y x
    · obtain ⟨r, path, hr⟩ := cover x hx dep
      exact ⟨r, hr, TransGen.to_reflTransGen path⟩
    · exact ⟨x, ⟨hx, fun y e => dep ⟨y, e⟩⟩, .refl⟩
  · rintro locate x hx ⟨y, e⟩
    obtain ⟨r, hr, path⟩ := locate x hx
    rcases reflTransGen_iff_eq_or_transGen.mp path with rfl | p
    · exact (hr.2 y e).elim
    · exact ⟨r, p, hr⟩

/-! ## Iteration and the scope of the quantifier over presence -/

/-- Starting from the empty predicate gives presence, then the present minima.
The fourth iterate always equals the second. -/
theorem two_cycle :
    step G (fun _ => False) = G.present ∧
    step G (step G (PresentMinimum G)) = PresentMinimum G := by
  constructor
  · funext x
    exact propext ⟨fun h => h.1, fun p => ⟨p, fun _ _ => id⟩⟩
  · funext x
    apply propext
    constructor
    · rintro ⟨px, below⟩
      refine ⟨px, fun y xy py => below y xy ⟨py, fun z yz hz => ?_⟩⟩
      exact below z (groundAccess_trans G x y z xy yz)
        ⟨hz.1, fun u zu hu => hz.2 u zu hu.1⟩
    · exact fun h => ⟨h.1, fun y xy hy => h.2 y xy hy.1⟩

/-- Existence is equivalent to convergence from every initial guess in three steps. -/
theorem three_steps_iff : (∀ S, step G (step G (step G S)) = PresentMinimum G) ↔
    PresentCoverage G := by
  constructor
  · intro converge
    apply (solvable_iff G).mp
    have eq := converge (fun _ => False)
    rw [(two_cycle G).1] at eq
    exact ⟨PresentMinimum G, fun x => (congrFun eq x).symm.to_iff⟩
  · intro cover S
    funext x
    apply propext
    constructor
    · rintro ⟨px, below⟩
      refine ⟨px, fun y xy py => ?_⟩
      obtain ⟨r, hr, ry⟩ := cover y py
      exact below r (TransGen.trans_right ry xy) ⟨hr.1, fun z rz h => hr.2 z rz h.1⟩
    · exact fun h => ⟨h.1, fun y xy hy => h.2 y xy hy.1⟩

/-- Evaluate the Löb formula just at the valuation where its atom means absence.
Contraposition gives the implication from a present ancestor to a present minimum. -/
theorem guarded_loeb_at (x : B) :
    ModalFormula.satisfies (groundAccess G) (fun _ : ℕ => {z | ¬ G.present z}) x
      (ModalFormula.loebFormula 0) ↔
    ((∃ y, groundAccess G x y ∧ G.present y) →
      ∃ r, groundAccess G x r ∧ PresentMinimum G r) := by
  change ((∀ y, groundAccess G x y → (∀ z, groundAccess G y z → ¬ G.present z) →
    ¬ G.present y) → ∀ y, groundAccess G x y → ¬ G.present y) ↔ _
  constructor
  · rintro loeb ⟨y, xy, py⟩
    by_contra none
    exact loeb (fun r xr below pr => none ⟨r, xr, pr, below⟩) y xy py
  · intro locate prem y xy py
    obtain ⟨r, xr, hr⟩ := locate ⟨y, xy, py⟩
    exact prem r xr hr.2 hr.1

/-- Global truth for one valuation is equivalent to solvability for one guard. -/
theorem guarded_loeb_iff :
    (∀ x, ModalFormula.satisfies (groundAccess G) (fun _ : ℕ => {z | ¬ G.present z}) x
      (ModalFormula.loebFormula 0)) ↔ ∃! S, Solves G S := by
  rw [unique_iff]
  constructor
  · intro loeb x hx
    by_cases dep : ∃ y, groundAccess G x y ∧ G.present y
    · obtain ⟨r, path, hr⟩ := (guarded_loeb_at G x).mp (loeb x) dep
      exact ⟨r, hr, TransGen.to_reflTransGen path⟩
    · exact ⟨x, ⟨hx, fun y xy py => dep ⟨y, xy, py⟩⟩, .refl⟩
  · intro cover x
    apply (guarded_loeb_at G x).mpr
    rintro ⟨y, xy, py⟩
    obtain ⟨r, hr, ry⟩ := cover y py
    exact ⟨r, TransGen.trans_right ry xy, hr⟩

/-- Requiring just this law for every choice of presence recovers well-foundedness. -/
theorem uniform_iff_wellFounded :
    (∀ E : B → Prop, ∃! S, Solves {G with present := E} S) ↔ WellFounded G.prior := by
  constructor
  · intro all
    apply WellFounded.wellFounded_iff_has_min.mpr
    rintro E ⟨x, hx⟩
    obtain ⟨r, hr, _⟩ := (unique_iff _).mp (all (fun z => z ∈ E)) x hx
    exact ⟨r, hr.1, fun y hy edge => hr.2 y (.single edge) hy⟩
  · intro wf E
    apply (unique_iff _).mpr
    intro x hx
    obtain ⟨r, ⟨pr, rx⟩, minimal⟩ := wf.transGen.has_min
      {z | E z ∧ ReflTransGen G.prior z x} ⟨x, hx, .refl⟩
    exact ⟨r, ⟨pr, fun y ry py => minimal y ⟨py, (TransGen.to_reflTransGen ry).trans rx⟩ ry⟩, rx⟩

/-- The uniform version and Löb validity have precisely the same frames. -/
theorem uniform_iff_loeb :
    (∀ E : B → Prop, ∃! S, Solves {G with present := E} S) ↔
      ModalFormula.FrameValid (groundAccess G) (ModalFormula.loebFormula (0 : ℕ)) :=
  (uniform_iff_wellFounded G).trans (grounding_loeb_correspondence G 0)

/-- Restricting to presence assignments closed under grounding gives the weaker
test that every point of the carrier has an ungrounded ancestor or is one. -/
theorem closed_uniform_iff :
    (∀ E : B → Prop, (∀ {a b}, G.prior a b → E b → E a) →
      ∃! S, Solves {G with present := E} S) ↔ Covers {G with present := fun _ => True} := by
  constructor
  · intro all
    exact (fixed_iff _ (fun _ _ => trivial)).mp (all _ (fun _ _ => trivial))
  · intro cover E back
    apply (fixed_iff _ back).mpr
    intro x px dep
    obtain ⟨r, path, hr⟩ := cover x trivial dep
    exact ⟨r, path, TransGen.closed' (r := G.prior) (P := E) (fun e h => back e h) path px, hr.2⟩

/-! ## Unity, confluence and preservation of root ancestry -/

/-- Any two ancestors of a present being have a common ancestor.
This quantifies over paths of arbitrary finite length, including zero. -/
def GroundingConfluence : Prop :=
  ∀ x a b, G.present x → ReflTransGen G.prior a x → ReflTransGen G.prior b x →
    ∃ c, ReflTransGen G.prior c a ∧ ReflTransGen G.prior c b

/-- Passing from a present dependent to any direct ground keeps every root
of that dependent among the ancestors of the ground. -/
def PreservesRoots : Prop :=
  ∀ x a r, G.present x → G.prior a x → Aseity G r → ReflTransGen G.prior r x →
    ReflTransGen G.prior r a

private theorem only_ancestor {r a : B} (hr : Aseity G r)
    (path : ReflTransGen G.prior a r) : a = r := by
  rcases path.cases_tail with eq | ⟨y, _, edge⟩
  · exact eq.symm
  · exact (hr.2 y edge).elim

theorem confluence_preserves_roots (join : GroundingConfluence G) : PreservesRoots G := by
  intro x a r hx edge hr rx
  obtain ⟨c, cr, ca⟩ := join x r a hx rx (.single edge)
  exact (only_ancestor G hr cr) ▸ ca

theorem confluence_iff_preserves_roots
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a) (cover : Covers G) :
    GroundingConfluence G ↔ PreservesRoots G := by
  refine ⟨confluence_preserves_roots G, fun keep => ?_⟩
  have along {r a x : B} (hr : Aseity G r) (ax : ReflTransGen G.prior a x) :
      G.present x → ReflTransGen G.prior r x → ReflTransGen G.prior r a := by
    induction ax with
    | refl => exact fun _ h => h
    | tail _ e ih => exact fun hx rx => ih (back e hx) (keep _ _ _ hx e hr rx)
  intro x a b hx ax bx
  obtain ⟨r, hr, rx⟩ := (covers_iff_locate G).mp cover x hx
  exact ⟨r, along hr ax hx rx, along hr bx hx rx⟩

/-- The forward transport argument needs only one starting root. -/
theorem common_root_of_connected {r : B} (hr : Aseity G r)
    (connected : GroundingConnected G) (keep : PreservesRoots G) :
    ∀ x, G.present x → ReflTransGen G.prior r x := by
  intro x hx
  have path := connected r x hr.1 hx
  clear hx
  induction path with
  | refl => exact .refl
  | tail _ link ih =>
    rcases link with ⟨ha, _, edge | edge⟩
    · exact ih.tail edge
    · exact keep _ _ _ ha edge hr ih

/-- With coverage, full joining replaces the local joining test of the
well-founded unity theorem. -/
theorem unity_iff_of_covers (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (cover : Covers G) (someone : ∃ x, G.present x) :
    (∃! g, Aseity G g) ↔ GroundingConnected G ∧ GroundingConfluence G := by
  have locate := (covers_iff_locate G).mp cover
  constructor
  · rintro ⟨g, _, one⟩
    have above (x : B) (hx : G.present x) : ReflTransGen G.prior g x := by
      obtain ⟨r, hr, path⟩ := locate x hx
      exact (one r hr) ▸ path
    have through {x : B} (p : ReflTransGen G.prior g x) : G.present x →
        ReflTransGen (GroundingLink G) g x ∧ ReflTransGen (GroundingLink G) x g := by
      induction p with
      | refl => exact fun _ => ⟨.refl, .refl⟩
      | tail _ e ih =>
        intro hb
        have ha := back e hb
        exact ⟨(ih ha).1.tail ⟨ha, hb, Or.inl e⟩, (ih ha).2.head ⟨hb, ha, Or.inr e⟩⟩
    constructor
    · intro a b ha hb
      exact (through (above a ha) ha).2.trans (through (above b hb) hb).1
    · apply (confluence_iff_preserves_roots G back cover).mpr
      intro x a r hx edge hr _
      exact (one r hr).symm ▸ above a (back edge hx)
  · rintro ⟨connected, join⟩
    obtain ⟨x, hx⟩ := someone
    obtain ⟨g, hg, _⟩ := locate x hx
    have above := common_root_of_connected G hg connected (confluence_preserves_roots G join)
    exact ⟨g, hg, fun r hr => (only_ancestor G hr (above r hr.1)).symm⟩

/-- In fact one known root plus connectedness and confluence already forces
coverage, even without backward presence. -/
theorem covers_of_root_and_confluence {r : B} (hr : Aseity G r)
    (connected : GroundingConnected G) (join : GroundingConfluence G) : Covers G := by
  have above := common_root_of_connected G hr connected (confluence_preserves_roots G join)
  exact (covers_iff_locate G).mpr fun x hx => ⟨r, hr, above x hx⟩

/-- The structural result feeds the existing DDF bridges. Necessary presence
uses the explanation premise. Non-composition and pure act use GroundLaws. -/
theorem one_necessary_source_of_covers {W : Type*} (orders : W → GroundOrder B P) (w : W)
    (laws : GroundLaws (orders w)) (cover : Covers (orders w))
    (someone : ∃ x, (orders w).present x) (connected : GroundingConnected (orders w))
    (join : GroundingConfluence (orders w))
    (explains : ∀ x, (orders w).present x → (∃ v, ¬ (orders v).present x) →
      ∃ p, (orders w).prior p x) :
    ∃! g, Aseity (orders w) g ∧ NonComposition (orders w) g ∧ ActusPurus (orders w) g ∧
      (∀ v, (orders v).present g) ∧
      ∀ x, (orders w).present x → ReflTransGen (orders w).prior g x := by
  obtain ⟨g, hg, one⟩ := (unity_iff_of_covers (orders w) (fun e h => laws.sustains e h)
    cover someone).mpr ⟨connected, join⟩
  obtain ⟨simple, act⟩ := simplicity_of_aseity laws hg
  exact ⟨g, ⟨hg, simple, act, necessary_presence_of_aseity orders explains hg,
    common_root_of_connected _ hg connected (confluence_preserves_roots _ join)⟩,
    fun r hr => one r hr.1⟩

/-! ## Following a single candidate root through infinite descent -/

/-- A present site with a finite route to r and a direct step that loses
every route to r. Only this one candidate is used in the test. -/
def RootLoss (r x : B) : Prop :=
  G.present x ∧ ReflTransGen G.prior r x ∧
    ∃ b, G.prior b x ∧ ¬ ReflTransGen G.prior r b

/-- At such a fork the retaining and losing branches have no common ancestor. -/
def SplitFork (r : B) : Prop :=
  ∃ x a b, G.present x ∧ G.prior a x ∧ G.prior b x ∧ ReflTransGen G.prior r a ∧
    ¬ ReflTransGen G.prior r b ∧
    ¬ ∃ c, ReflTransGen G.prior c a ∧ ReflTransGen G.prior c b

/-- Successive sites can be separated by several ordinary grounding steps. -/
def LossStep (r y x : B) : Prop :=
  RootLoss G r y ∧ groundAccess G x y ∧ RootLoss G r x

def InfiniteLoss (r : B) : Prop :=
  ∃ f : ℕ → B, (∀ n, RootLoss G r (f n)) ∧ ∀ n, groundAccess G (f n) (f (n + 1))

theorem loss_wellFounded_iff (r : B) : WellFounded (LossStep G r) ↔ ¬ InfiniteLoss G r := by
  constructor
  · rintro wf ⟨f, loss, chain⟩
    exact accessible_excludes_regress (wf.apply (f 0))
      ⟨f, rfl, fun n => ⟨loss (n + 1), chain n, loss n⟩⟩
  · intro stop
    exact ⟨fun x => by
      by_contra bad
      obtain ⟨f, _, steps⟩ := not_acc_iff_exists_descending_chain.mp bad
      exact stop ⟨f, fun n => (steps n).2.2, fun n => (steps n).2.1⟩⟩

/-- In a connected present domain, failure of universal ancestry has a
one-edge witness. No assumptions about other roots are needed. -/
theorem universal_iff_no_loss (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (pr : G.present r) :
    (∀ x, G.present x → ReflTransGen G.prior r x) ↔ ¬ ∃ x, RootLoss G r x := by
  constructor
  · rintro above ⟨_, hx, _, b, edge, lost⟩
    exact lost (above b (back edge hx))
  · intro none x hx
    have path := connected r x pr hx
    clear hx
    induction path with
    | refl => exact .refl
    | tail _ link ih =>
      rcases link with ⟨ha, _, e | e⟩
      · exact ih.tail e
      · by_contra lost
        exact none ⟨_, ha, ih, _, e, lost⟩

private theorem loss_on_path (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    {r c a : B} (ca : ReflTransGen G.prior c a) (lost : ¬ ReflTransGen G.prior r c)
    (ha : G.present a) (ra : ReflTransGen G.prior r a) :
    ∃ y, RootLoss G r y ∧ ReflTransGen G.prior y a := by
  induction ca with
  | refl => exact (lost ra).elim
  | @tail b a _ edge ih =>
    by_cases rb : ReflTransGen G.prior r b
    · obtain ⟨y, hy, yb⟩ := ih (back edge ha) rb
      exact ⟨y, hy, yb.tail edge⟩
    · exact ⟨a, ⟨ha, ra, b, edge, rb⟩, .refl⟩

/-- A joined fork pushes a loss strictly farther down the branch retaining r.
The proof needs only the joining of mixed forks for this particular r. -/
theorem loss_descends (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    {r x : B} (hr : Aseity G r) (noSplit : ¬ SplitFork G r) (hx : RootLoss G r x) :
    ∃ y, LossStep G r y x := by
  obtain ⟨px, rx, b, bx, lost⟩ := hx
  rcases rx.cases_tail with eq | ⟨a, ra, ax⟩
  · exact (hr.2 b (eq ▸ bx)).elim
  have join : ∃ c, ReflTransGen G.prior c a ∧ ReflTransGen G.prior c b := by
    by_contra fails
    exact noSplit ⟨x, a, b, px, ax, bx, ra, lost, fails⟩
  obtain ⟨c, ca, cb⟩ := join
  obtain ⟨y, hy, ya⟩ := loss_on_path G back ca (fun rc => lost (rc.trans cb)) (back ax px) ra
  exact ⟨y, hy, TransGen.tail' ya ax, px, ra.tail ax, b, bx, lost⟩

/-- Exact obstruction without any global termination, coverage or local joining
assumption. A finite unjoinable mixed fork or a descending sequence of losses
accounts for every failure of a candidate to reach all present beings. -/
theorem failure_iff_split_or_infinite_loss
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (hr : Aseity G r) :
    (¬ ∀ x, G.present x → ReflTransGen G.prior r x) ↔ SplitFork G r ∨ InfiniteLoss G r := by
  rw [universal_iff_no_loss G back connected hr.1, not_not]
  constructor
  · rintro ⟨x, hx⟩
    by_cases split : SplitFork G r
    · exact Or.inl split
    right
    by_contra stop
    have wf := (loss_wellFounded_iff G r).mpr stop
    obtain ⟨m, hm, minimal⟩ := wf.has_min {z | RootLoss G r z} ⟨x, hx⟩
    obtain ⟨y, stepDown⟩ := loss_descends G back hr split hm
    exact minimal y stepDown.1 stepDown
  · rintro (⟨x, a, b, hx, ax, bx, ra, lost, _⟩ | ⟨f, loss, _⟩)
    · exact ⟨x, hx, ra.tail ax, b, bx, lost⟩
    · exact ⟨f 0, loss 0⟩

theorem no_split_of_local_join (join : GroundingLocalJoin G) (r : B) : ¬ SplitFork G r := by
  rintro ⟨x, a, b, hx, ax, bx, _, _, fails⟩
  exact fails (join x a b hx ax bx)

/-- The termination test is confined to the sites where this root can be lost. -/
theorem universal_iff_loss_wellFounded
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (hr : Aseity G r) (noSplit : ¬ SplitFork G r) :
    (∀ x, G.present x → ReflTransGen G.prior r x) ↔ WellFounded (LossStep G r) := by
  have failure := failure_iff_split_or_infinite_loss G back connected hr
  rw [or_iff_right noSplit] at failure
  rw [loss_wellFounded_iff, ← failure, not_not]

/-- A single application of the original fixed-point test detects the same
obstruction. At the loss sites every candidate minimum has a deeper loss. -/
theorem universal_iff_loss_equation
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (hr : Aseity G r) (noSplit : ¬ SplitFork G r) :
    (∀ x, G.present x → ReflTransGen G.prior r x) ↔
      ∃! S, Solves {G with present := RootLoss G r} S := by
  rw [universal_iff_no_loss G back connected hr.1, unique_iff]
  constructor
  · exact fun none x hx => (none ⟨x, hx⟩).elim
  · rintro cover ⟨x, hx⟩
    obtain ⟨m, hm, _⟩ := cover x hx
    obtain ⟨y, stepDown⟩ := loss_descends G back hr noSplit hm.1
    exact hm.2 y stepDown.2.1 stepDown.1

/-- With coverage, one candidate's test suffices to decide unity.
All other grounding paths may continue without bound. -/
theorem unity_iff_loss_equation
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (cover : Covers G) (connected : GroundingConnected G) (join : GroundingLocalJoin G)
    {r : B} (hr : Aseity G r) :
    (∃! g, Aseity G g) ↔ ∃! S, Solves {G with present := RootLoss G r} S := by
  rw [← universal_iff_loss_equation G back connected hr (no_split_of_local_join G join r)]
  constructor
  · intro one x hx
    obtain ⟨a, ha, ax⟩ := (covers_iff_locate G).mp cover x hx
    exact (one.unique ha hr) ▸ ax
  · intro above
    exact ⟨r, hr, fun s hs => (only_ancestor G hs (above s hs.1)).symm⟩

/-- With one candidate and joining only across its boundary, the equation on
loss sites is equivalent to solving the ordinary equation and finding exactly
one member of the resulting root set. Coverage is derived on the reverse path. -/
theorem loss_equation_iff_covered_unity
    (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (hr : Aseity G r) (noSplit : ¬ SplitFork G r) :
    (∃! S, Solves {G with present := RootLoss G r} S) ↔
      (∃! S, Solves G S) ∧ (∃! g, Aseity G g) := by
  rw [← universal_iff_loss_equation G back connected hr noSplit, fixed_iff G back]
  constructor
  · intro above
    exact ⟨(covers_iff_locate G).mpr (fun x hx => ⟨r, hr, above x hx⟩),
      ⟨r, hr, fun g hg => (only_ancestor G hg (above g hg.1)).symm⟩⟩
  · rintro ⟨cover, one⟩ x hx
    obtain ⟨a, ha, ax⟩ := (covers_iff_locate G).mp cover x hx
    exact (one.unique ha hr) ▸ ax

/-! ## Sharpness witnesses -/

/-- With absolute root coverage even two steps are enough from any seed. -/
theorem two_steps_iff : (∀ S, step G (step G S) = Aseity G) ↔ Covers G := by
  constructor
  · intro h
    have eq := h (step G G.present)
    rw [h G.present] at eq
    exact (aseity_solves_iff G).mp fun x => (congrFun eq x).symm.to_iff
  · intro cover S
    funext x
    apply propext
    constructor
    · rintro ⟨px, below⟩
      refine ⟨px, fun y edge => ?_⟩
      obtain ⟨r, xr, hr⟩ := cover x px ⟨y, edge⟩
      refine below r xr ⟨hr.1, fun _ path _ => ?_⟩
      obtain ⟨z, _, e⟩ := TransGen.tail'_iff.mp path
      exact hr.2 z e
    · rintro ⟨px, root⟩
      refine ⟨px, fun _ path _ => ?_⟩
      obtain ⟨z, _, e⟩ := TransGen.tail'_iff.mp path
      exact root z e

private def plain (present : B → Prop) (prior : B → B → Prop) : GroundOrder B Unit where
  present := present
  subsists := fun _ => True
  prior := prior
  properPrinciple := fun _ _ => False
  passive := fun _ _ => False

/-- Two roots share one dependent. A single loss suffices for failure
when the two immediate branches cannot rejoin. -/
def fork : GroundOrder (Fin 3) Unit :=
  plain (fun _ => True) (fun a b => a ≠ 2 ∧ b = 2)

theorem finite_split_example :
    GroundingConnected fork ∧ Aseity fork 0 ∧ SplitFork fork 0 ∧
    WellFounded fork.prior ∧ (∃! S, Solves {fork with present := RootLoss fork 0} S) ∧
    ¬ ReflTransGen fork.prior 0 1 := by
  have wf : WellFounded fork.prior := (measure (fun x : Fin 3 => x.val)).wf.mono (by
    intro a b edge
    change a ≠ 2 ∧ b = 2 at edge
    change a.val < b.val
    omega)
  have zero : Aseity fork 0 := ⟨trivial, fun _ e => (by decide : (0 : Fin 3) ≠ 2) e.2⟩
  have one : Aseity fork 1 := ⟨trivial, fun _ e => (by decide : (1 : Fin 3) ≠ 2) e.2⟩
  have lost : ¬ ReflTransGen fork.prior 0 1 := fun p =>
    (by decide : (0 : Fin 3) ≠ 1) (only_ancestor fork one p)
  have hub (x : Fin 3) : ReflTransGen (GroundingLink fork) x 2 ∧
      ReflTransGen (GroundingLink fork) 2 x := by
    by_cases h : x = 2
    · subst x
      exact ⟨.refl, .refl⟩
    · exact ⟨.single ⟨trivial, trivial, Or.inl ⟨h, rfl⟩⟩,
        .single ⟨trivial, trivial, Or.inr ⟨h, rfl⟩⟩⟩
  refine ⟨fun x y _ _ => (hub x).1.trans (hub y).2, zero, ?_, wf,
    (uniform_iff_wellFounded fork).mpr wf _, lost⟩
  refine ⟨2, 0, 1, trivial, ⟨by decide, rfl⟩, ⟨by decide, rfl⟩, .refl, lost, ?_⟩
  rintro ⟨a, p, q⟩
  exact lost ((only_ancestor fork zero p) ▸ q)

/-- In a three-point chain the middle being is absent. The endpoints are present. -/
def gap : GroundOrder (Fin 3) Unit :=
  plain (fun x => x ≠ 1) (fun a b => a.val + 1 = b.val)

theorem dependence_detection_strict :
    Covers gap ∧ DetectsDependence gap ∧
    ¬ (∀ a b, gap.prior a b → gap.present b → gap.present a) := by
  have cover : Covers gap := by
    rintro x hx ⟨y, edge⟩
    have root : Aseity gap 0 := by
      refine ⟨show (0 : Fin 3) ≠ 1 by decide, fun z e => ?_⟩
      change z.val + 1 = 0 at e
      omega
    refine ⟨0, ?_, root⟩
    change x ≠ 1 at hx
    change y.val + 1 = x.val at edge
    have eq : x = 2 := by omega
    rw [eq]
    exact TransGen.tail (b := (1 : Fin 3)) (.single rfl) rfl
  exact ⟨cover, ((covers_iff gap).mp cover).2,
    fun h => h 1 2 rfl (show (2 : Fin 3) ≠ 1 by decide) rfl⟩

/-- The opposite placement of the absent point separates solvability from aseity. -/
def missingSource : GroundOrder (Fin 3) Unit := {gap with present := fun x => x ≠ 0}

theorem missing_source_example :
    (∃! S, Solves missingSource S) ∧ (∀ x, ¬ Aseity missingSource x) ∧
    step missingSource (step missingSource (fun _ => True)) ≠ PresentMinimum missingSource := by
  have wf : WellFounded gap.prior := (measure (fun x : Fin 3 => x.val)).wf.mono
    (fun a b edge => show a.val < b.val from Nat.lt_of_succ_le (Nat.le_of_eq edge))
  have none (x : Fin 3) : ¬ Aseity missingSource x := by
    fin_cases x
    · exact fun h => h.1 rfl
    · exact fun h => h.2 0 rfl
    · exact fun h => h.2 1 rfl
  refine ⟨(uniform_iff_wellFounded gap).mpr wf (fun x => x ≠ 0), none, ?_⟩
  intro eq
  have selected : step missingSource (step missingSource (fun _ => True)) 2 := by
    refine ⟨show (2 : Fin 3) ≠ 0 by decide, fun y _ hy =>
      none y ⟨hy.1, fun z e => hy.2 z (.single e) trivial⟩⟩
  rw [eq] at selected
  exact selected.2 1 (.single rfl) (show (1 : Fin 3) ≠ 0 by decide)

/-- Zero directly grounds every positive integer. Larger positive integers
also ground all smaller positive integers. -/
def exampleG : GroundOrder ℕ Unit :=
  plain (fun _ => True) (fun a b => 0 < b ∧ (a = 0 ∨ b < a))

theorem infinite_example :
    ¬ WellFounded exampleG.prior ∧ (∃! r, Aseity exampleG r) ∧ (∃! S, Solves exampleG S) := by
  have zero : Aseity exampleG 0 := ⟨trivial, fun _ h => (Nat.lt_irrefl 0) h.1⟩
  refine ⟨?_, ⟨0, zero, ?_⟩, (fixed_iff exampleG (fun _ _ => trivial)).mpr ?_⟩
  · intro wf
    exact accessible_excludes_regress (wf.apply 1) ⟨fun n => n + 1, rfl,
      fun n => ⟨Nat.succ_pos n, Or.inr (Nat.lt_succ_self _)⟩⟩
  · intro r hr
    exact Nat.eq_zero_of_not_pos (fun pos => hr.2 0 ⟨pos, Or.inl rfl⟩)
  · rintro x _ ⟨_, edge⟩
    exact ⟨0, .single ⟨edge.1, Or.inl rfl⟩, zero⟩

/-- Every closed presence assignment on this example works, yet some unrestricted
assignment fails and the full Löb test fails. -/
theorem infinite_scope_separation :
    (∀ E : ℕ → Prop, (∀ {a b}, exampleG.prior a b → E b → E a) →
      ∃! S, Solves {exampleG with present := E} S) ∧
    ¬ ModalFormula.FrameValid (groundAccess exampleG) (ModalFormula.loebFormula (0 : ℕ)) ∧
    ¬ ∃ S, Solves {exampleG with present := fun n => 0 < n} S := by
  refine ⟨(closed_uniform_iff exampleG).mpr
      ((fixed_iff exampleG (fun _ _ => trivial)).mp infinite_example.2.2),
    fun valid => infinite_example.1 ((grounding_loeb_correspondence exampleG 0).mpr valid), ?_⟩
  intro sol
  obtain ⟨r, hr, _⟩ := (solvable_iff _).mp sol 1 (Nat.succ_pos 0)
  exact hr.2 (r + 1) (.single ⟨hr.1, Or.inr (Nat.lt_succ_self _)⟩) (Nat.succ_pos r)

/-- Two roots and an infinite sequence of dependents. -/
inductive Node where
  | root (b : Bool)
  | level (n : ℕ)

open Node

/-- Each level depends immediately on the next level and on its parity root. -/
inductive AlternatingPrior : Node → Node → Prop where
  | next (n : ℕ) : AlternatingPrior (level (n + 1)) (level n)
  | base (n : ℕ) : AlternatingPrior (root (n % 2 == 0)) (level n)

def alternating : GroundOrder Node Unit := plain (fun _ => True) AlternatingPrior

theorem alternating_roots (x : Node) :
    Aseity alternating x ↔ x = root true ∨ x = root false := by
  constructor
  · intro hx
    cases x with
    | root b => cases b <;> simp
    | level n => exact (hx.2 _ (.next n)).elim
  · rintro (rfl | rfl) <;> exact ⟨trivial, fun _ edge => nomatch edge⟩

private theorem alternating_base (b : Bool) : Aseity alternating (root b) := by
  cases b <;> simp [alternating_roots]

private theorem alternating_cover : Covers alternating := by
  rintro x _ ⟨y, e⟩
  cases e with
  | next n | base n => exact ⟨_, .single (.base n), alternating_base _⟩

/-- A strict rank rules out all cycles, including longer cycles. -/
theorem alternating_acyclic (x : Node) : ¬ groundAccess alternating x x := by
  let rank : Node → WithTop ℕ
    | root _ => ⊤
    | level n => ↑n
  have grows {a b : Node} (e : alternating.prior a b) : rank b < rank a := by
    cases e with
    | next n => exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
    | base n => exact WithTop.coe_lt_top n
  have along {a b : Node} (p : TransGen alternating.prior a b) : rank b < rank a := by
    induction p with
    | single e => exact grows e
    | tail _ e ih => exact lt_trans (grows e) ih
  exact fun p => lt_irrefl _ (along p)

private theorem alternating_connected : GroundingConnected alternating := by
  have levels (n : ℕ) : ReflTransGen (GroundingLink alternating) (level n) (level 0) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.head ⟨trivial, trivial, Or.inl (.next n)⟩
  have hub (x : Node) : ReflTransGen (GroundingLink alternating) x (level 0) := by
    cases x with
    | level n => exact levels n
    | root b =>
      cases b
      · exact (levels 1).head ⟨trivial, trivial, Or.inl (.base 1)⟩
      · exact (levels 0).head ⟨trivial, trivial, Or.inl (.base 0)⟩
  have rev {a b : Node} (p : ReflTransGen (GroundingLink alternating) a b) :
      ReflTransGen (GroundingLink alternating) b a := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head ⟨e.2.1, e.1, e.2.2.symm⟩
  exact fun a b _ _ => (hub a).trans (rev (hub b))

private theorem alternating_local : GroundingLocalJoin alternating := by
  have via (n : ℕ) :
      ReflTransGen alternating.prior (root (n % 2 == 0)) (level (n + 1)) := by
    have p : ReflTransGen alternating.prior (root ((n + 2) % 2 == 0)) (level (n + 1)) :=
      (ReflTransGen.single (.base (n + 2))).tail (.next (n + 1))
    rwa [Nat.add_mod_right] at p
  intro x a b _ ea eb
  cases ea with
  | next n =>
    cases eb with
    | next => exact ⟨_, .refl, .refl⟩
    | base => exact ⟨_, via n, .refl⟩
  | base n =>
    cases eb with
    | next => exact ⟨_, .refl, via n⟩
    | base => exact ⟨_, .refl, .refl⟩

/-- Coverage, acyclicity, connectedness and joining of every direct fork
coexist with exactly two roots and a unique solution to the recursive law. -/
theorem alternating_example :
    (∀ x, ¬ groundAccess alternating x x) ∧ ¬ WellFounded alternating.prior ∧
    Covers alternating ∧ GroundingConnected alternating ∧ GroundingLocalJoin alternating ∧
    (∃! S, Solves alternating S) ∧
    (∀ x, Aseity alternating x ↔ x = root true ∨ x = root false) ∧
    (¬ ∃! r, Aseity alternating r) ∧ ¬ GroundingConfluence alternating := by
  have two : ¬ ∃! r, Aseity alternating r := by
    rintro ⟨r, _, one⟩
    have eq := (one _ (alternating_base true)).trans (one _ (alternating_base false)).symm
    cases eq
  have back : ∀ {a b}, alternating.prior a b → alternating.present b → alternating.present a :=
    fun _ _ => trivial
  refine ⟨alternating_acyclic, fun wf => accessible_excludes_regress (wf.apply (level 0))
    ⟨level, rfl, fun n => .next n⟩, alternating_cover, alternating_connected, alternating_local,
    (fixed_iff _ back).mpr alternating_cover, alternating_roots, two, ?_⟩
  exact fun join => two ((unity_iff_of_covers _ back alternating_cover ⟨level 0, trivial⟩).mpr
    ⟨alternating_connected, join⟩)

/-! ## Why the loss test uses paths between marked points -/

private theorem alternating_reaches_true (n : ℕ) :
    ReflTransGen alternating.prior (root true) (level n) := by
  by_cases even : n % 2 = 0
  · have p : ReflTransGen alternating.prior (root (n % 2 == 0)) (level n) :=
      .single (.base n)
    simpa only [even, beq_self_eq_true] using p
  · have p : ReflTransGen alternating.prior (root ((n + 1) % 2 == 0)) (level n) :=
      (ReflTransGen.single (.base (n + 1))).tail (.next n)
    have even' : (n + 1) % 2 = 0 := by omega
    simpa only [even', beq_self_eq_true] using p

theorem alternating_loss_iff (n : ℕ) :
    RootLoss alternating (root true) (level n) ↔ n % 2 = 1 := by
  constructor
  · rintro ⟨_, _, b, edge, lost⟩
    cases edge with
    | next n => exact (lost (alternating_reaches_true _)).elim
    | base n =>
      by_contra odd
      have even : n % 2 = 0 := by omega
      rw [even, beq_self_eq_true] at lost
      exact lost .refl
  · intro odd
    refine ⟨trivial, alternating_reaches_true n, _, .base n, fun p => ?_⟩
    have eq := only_ancestor alternating (alternating_base _) p
    simp [odd] at eq

/-- For the even root, no two losses are adjacent, yet the odd levels
give an infinite descent of losses. Restricting direct edges first fails. -/
theorem alternating_loss_separation :
    (∀ a b, RootLoss alternating (root true) a → RootLoss alternating (root true) b →
      ¬ alternating.prior a b) ∧
    InfiniteLoss alternating (root true) ∧
    ¬ ∃ S, Solves {alternating with present := RootLoss alternating (root true)} S := by
  have back : ∀ {a b}, alternating.prior a b → alternating.present b → alternating.present a :=
    fun _ _ => trivial
  refine ⟨?_, ⟨fun n => level (2 * n + 1), ?_, ?_⟩, ?_⟩
  · intro a b ha hb edge
    cases edge with
    | next n =>
      have p := (alternating_loss_iff (n + 1)).mp ha
      have q := (alternating_loss_iff n).mp hb
      omega
    | base n =>
      obtain ⟨_, _, z, e, _⟩ := ha
      cases e
  · intro n
    exact (alternating_loss_iff _).mpr (by omega)
  · intro n
    change TransGen alternating.prior (level (2 * (n + 1) + 1)) (level (2 * n + 1))
    rw [show 2 * (n + 1) + 1 = 2 * n + 1 + 1 + 1 by omega]
    exact TransGen.tail (.single (.next (2 * n + 1 + 1))) (.next (2 * n + 1))
  · rintro ⟨S, h⟩
    apply alternating_example.2.2.2.2.2.2.2.1
    exact (unity_iff_loss_equation alternating back alternating_cover alternating_connected
      alternating_local (alternating_base true)).mpr ⟨S, h, fun _ k => unique _ k h⟩

/-! ## A unique root can still leave part of a connected order unexplained -/

namespace Uncovered

inductive Point where
  | source
  | upper (n : ℕ)
  | lower (n : ℕ)

open Point

/-- The upper chain can exit to the root at even levels and to a rootless
lower chain at odd levels. -/
def target (n : ℕ) : Point := if n % 2 = 0 then source else lower (n + 1)

inductive Edge : Point → Point → Prop where
  | up (n : ℕ) : Edge (upper (n + 1)) (upper n)
  | down (n : ℕ) : Edge (lower (n + 1)) (lower n)
  | exitAt (n : ℕ) : Edge (target n) (upper n)

def order : GroundOrder Point Unit := plain (fun _ => True) Edge

private theorem acyclic (x : Point) : ¬ groundAccess order x x := by
  let rank : Point → WithTop ℕ
    | source => ⊤
    | upper n | lower n => ↑n
  have grows {a b : Point} (e : order.prior a b) : rank b < rank a := by
    cases e with
    | up n | down n => exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
    | exitAt n =>
      unfold target
      split
      · exact WithTop.coe_lt_top n
      · exact WithTop.coe_lt_coe.mpr (Nat.lt_succ_self n)
  have along {a b : Point} (p : TransGen order.prior a b) : rank b < rank a := by
    induction p with
    | single e => exact grows e
    | tail _ e ih => exact lt_trans (grows e) ih
  exact fun p => lt_irrefl _ (along p)

private theorem connected : GroundingConnected order := by
  have upperPath (n : ℕ) : ReflTransGen (GroundingLink order) (upper n) (upper 0) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.head ⟨trivial, trivial, Or.inl (.up n)⟩
  have lowerPath (n : ℕ) : ReflTransGen (GroundingLink order) (lower n) (lower 0) := by
    induction n with
    | zero => exact .refl
    | succ n ih => exact ih.head ⟨trivial, trivial, Or.inl (.down n)⟩
  have rev {a b : Point} (p : ReflTransGen (GroundingLink order) a b) :
      ReflTransGen (GroundingLink order) b a := by
    induction p with
    | refl => exact .refl
    | tail _ e ih => exact ih.head ⟨e.2.1, e.1, e.2.2.symm⟩
  have hub (x : Point) : ReflTransGen (GroundingLink order) x (upper 0) := by
    cases x with
    | source => exact .single ⟨trivial, trivial, Or.inl (.exitAt 0)⟩
    | upper n => exact upperPath n
    | lower n =>
      have bridge : ReflTransGen (GroundingLink order) (lower 2) (upper 0) :=
        (upperPath 1).head ⟨trivial, trivial, Or.inl (.exitAt 1)⟩
      exact ((lowerPath n).trans (rev (lowerPath 2))).trans bridge
  exact fun a b _ _ => (hub a).trans (rev (hub b))

private theorem localJoin : GroundingLocalJoin order := by
  have via (n : ℕ) : ∃ c, ReflTransGen order.prior c (upper (n + 1)) ∧
      ReflTransGen order.prior c (target n) := by
    refine ⟨target (n + 2), (ReflTransGen.single (.exitAt (n + 2))).tail (.up (n + 1)), ?_⟩
    unfold target
    rw [Nat.add_mod_right]
    split
    · exact .refl
    · exact (ReflTransGen.single (.down (n + 2))).tail (.down (n + 1))
  intro x a b _ ea eb
  cases ea with
  | up n =>
    cases eb with
    | up => exact ⟨_, .refl, .refl⟩
    | exitAt => exact via n
  | exitAt n =>
    cases eb with
    | up =>
      obtain ⟨c, p, q⟩ := via n
      exact ⟨c, q, p⟩
    | exitAt => exact ⟨_, .refl, .refl⟩
  | down n =>
    cases eb
    exact ⟨_, .refl, .refl⟩

/-- Every point is present. The lower chain has no route to the unique root,
despite acyclicity, connectedness and successful joining of all direct forks. -/
theorem unique_without_coverage :
    (∀ x, ¬ groundAccess order x x) ∧ GroundingConnected order ∧ GroundingLocalJoin order ∧
    (∃! r, Aseity order r) ∧ ¬ Covers order ∧ InfiniteLoss order source ∧
    ¬ ∃ S, Solves order S := by
  have hr : Aseity order source := ⟨trivial, fun _ e => nomatch e⟩
  have one : ∃! r, Aseity order r := by
    refine ⟨source, hr, fun r h => ?_⟩
    cases r with
    | source => rfl
    | upper n => exact (h.2 _ (.up n)).elim
    | lower n => exact (h.2 _ (.down n)).elim
  have trapped {a b : Point} (e : order.prior a b) : (∃ n, b = lower n) → ∃ n, a = lower n := by
    rintro ⟨n, rfl⟩
    cases e
    exact ⟨_, rfl⟩
  have lost : ¬ ReflTransGen order.prior source (lower 0) := by
    intro p
    have chain {a b : Point} (path : ReflTransGen order.prior a b) :
        (∃ n, b = lower n) → ∃ n, a = lower n := by
      induction path with
      | refl => exact id
      | tail _ e ih => exact fun h => ih (trapped e h)
    obtain ⟨_, eq⟩ := chain p ⟨0, rfl⟩
    cases eq
  have missing : ¬ Covers order := by
    intro cover
    obtain ⟨a, ha, p⟩ := (covers_iff_locate order).mp cover (lower 0) trivial
    exact lost ((one.unique ha hr) ▸ p)
  have fail := (failure_iff_split_or_infinite_loss order (fun _ _ => trivial)
    connected hr).mp (fun above => lost (above _ trivial))
  exact ⟨acyclic, connected, localJoin, one, missing,
    fail.resolve_left (no_split_of_local_join _ localJoin _), fun ⟨S, h⟩ =>
      missing ((fixed_iff order (fun _ _ => trivial)).mp ⟨S, h, fun _ k => unique order k h⟩)⟩

end Uncovered

/-- Testing a specified singleton requires only a root and coverage by that
one root, for a population closed under direct predecessors. -/
theorem singleton_iff (back : ∀ {a b}, G.prior a b → G.present b → G.present a) (r : B) :
    Solves G (fun x => x = r) ↔
      Aseity G r ∧ ∀ x, G.present x → ReflTransGen G.prior r x := by
  constructor
  · intro sol
    have eq := solution_eq_minimum G sol
    have m : PresentMinimum G r := by rw [← eq]
    refine ⟨⟨m.1, ?_⟩, ?_⟩
    · intro b e
      exact m.2 b (.single e) (back e m.1)
    · intro x hx
      by_cases same : x = r
      · rw [same]
      by_contra no
      exact same ((sol x).mpr ⟨hx, fun y path e => by
        subst y
        exact no path.to_reflTransGen⟩)
  · rintro ⟨hr,above⟩ x
    constructor
    · rintro rfl
      exact ⟨hr.1, fun y path _ => by
        cases path with
        | single e => exact hr.2 _ e
        | tail _ e => exact hr.2 _ e⟩
    · rintro ⟨hx,avoid⟩
      rcases (above x hx).cases_tail with e | ⟨y,p,q⟩
      · exact e
      · exact (avoid r (TransGen.tail' p q) rfl).elim

/-- A proposed singleton has a complete pair of failure witnesses. -/
theorem singleton_obstructions (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (hr : Aseity G r) :
    (¬ Solves G (fun x => x = r)) ↔ SplitFork G r ∨ InfiniteLoss G r := by
  rw [singleton_iff G back, and_iff_right hr, failure_iff_split_or_infinite_loss G back connected hr]

/-- Test only mixed forks of this candidate and the original equation on
its loss sites. No prior coverage, global joining or termination is needed. -/
theorem singleton_by_loss_test (back : ∀ {a b}, G.prior a b → G.present b → G.present a)
    (connected : GroundingConnected G) {r : B} (hr : Aseity G r) :
    Solves G (fun x => x = r) ↔
      ¬ SplitFork G r ∧ ∃! S, Solves {G with present := RootLoss G r} S := by
  constructor
  · intro h
    have no : ¬ SplitFork G r :=
      fun split => (singleton_obstructions G back connected hr).mpr (.inl split) h
    exact ⟨no,(universal_iff_loss_equation G back connected hr no).mp
      ((singleton_iff G back r).mp h).2⟩
  · rintro ⟨no,sol⟩
    exact (singleton_iff G back r).mpr ⟨hr,
      (universal_iff_loss_equation G back connected hr no).mpr sol⟩

end DDF.Reality.AseityCoverage
