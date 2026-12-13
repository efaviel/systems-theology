import DDF.Physics.SpacetimeCausalityAndRelativity
import DDF.Foundations.CausalGraphsAndProvenance
import Mathlib

/-!
# Causal diamonds, lightlike lines and finite interval abundances

Comparability inside a closed Minkowski diamond detects the null rulings.
In a locally finite causal set, labeled covers recover causal order. Two
bounded finite orders agree on every chain count and interval abundance,
yet a four-point suborder distinguishes them in either time orientation.
-/

namespace DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

open DDF.Physics.SpacetimeCausalityAndRelativity

universe u

/-- The strict interval excludes both tips, including for a covering pair. -/
def openDiamond {α : Type*} (r : α → α → Prop) (x y : α) : Set α :=
  {z | r x z ∧ r z y}

/-- Local finiteness places no bound on the cardinality of the carrier. -/
structure CausalSet (α : Type u) where
  before : α → α → Prop
  irrefl : ∀ x, ¬ before x x
  trans : ∀ {x y z}, before x y → before y z → before x z
  finiteDiamond : ∀ x y, (openDiamond before x y).Finite

theorem CausalSet.asymm {α : Type*} (C : CausalSet α) {x y : α}
    (h : C.before x y) : ¬ C.before y x := fun k => C.irrefl x (C.trans h k)

/-- The two-sided integer clock is an infinite, locally finite causal set. -/
def integerClock : CausalSet ℤ where
  before := (· < ·)
  irrefl := lt_irrefl
  trans := lt_trans
  finiteDiamond := Set.finite_Ioo

/-- A link retains the identities of the tips of an empty interval. -/
def CausalSet.Link {α : Type*} (C : CausalSet α) (a b : α) : Prop :=
  C.before a b ∧ openDiamond C.before a b = ∅

/-- Labeled covers generate the order even on an infinite carrier. Splitting
at an interior event strictly decreases both finite interval sizes. -/
theorem CausalSet.before_iff_link_path {α : Type*} (C : CausalSet α) (x y : α) :
    C.before x y ↔ Relation.TransGen C.Link x y := by
  constructor
  · intro xy
    suffices build : ∀ n a b, (openDiamond C.before a b).ncard = n → C.before a b →
        Relation.TransGen C.Link a b from build _ x y rfl xy
    intro n
    induction n using Nat.strong_induction_on with
    | ind n ih =>
      intro a b size ab
      by_cases empty : openDiamond C.before a b = ∅
      · exact .single ⟨ab, empty⟩
      · obtain ⟨z, hz⟩ := Set.nonempty_iff_ne_empty.mpr empty
        have smaller {s : Set α} (sub : s ⊆ openDiamond C.before a b) (out : z ∉ s) : s.ncard < n := by
          rw [← size]
          exact Set.ncard_lt_ncard ⟨sub, fun back => out (back hz)⟩ (C.finiteDiamond a b)
        have left := smaller (s := openDiamond C.before a z)
          (fun _ k => ⟨k.1, C.trans k.2 hz.2⟩) (fun k => C.irrefl z k.2)
        have right := smaller (s := openDiamond C.before z b)
          (fun _ k => ⟨C.trans hz.1 k.1, k.2⟩) (fun k => C.irrefl z k.1)
        exact (ih _ left a z rfl hz.1).trans (ih _ right z b rfl hz.2)
  · intro path
    induction path with
    | single h => exact h.1
    | tail _ h ih => exact C.trans ih h.1

/-- Transport of labeled open intervals holds for arbitrary relational isomorphisms. -/
theorem image_openDiamond {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (x y : α) : e '' openDiamond r x y = openDiamond s (e x) (e y) := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image]
  exact (and_congr e.map_rel_iff e.map_rel_iff).symm

abbrev CausalAut := (CausalFuture (E := ℝ)) ≃r (CausalFuture (E := ℝ))

theorem causal_bijection_preserves_diamonds (e : CausalAut) (a b c d : Minkowski11) :
    e '' openDiamond CausalFuture a b = openDiamond CausalFuture (e a) (e b) ∧
    (openDiamond CausalFuture a b ⊆ openDiamond CausalFuture c d ↔
      openDiamond CausalFuture (e a) (e b) ⊆ openDiamond CausalFuture (e c) (e d)) := by
  refine ⟨image_openDiamond e a b, ?_⟩
  rw [← image_openDiamond e a b, ← image_openDiamond e c d]
  exact (Set.image_subset_image_iff e.injective).symm

theorem causalAut_closed_order (e : CausalAut) (p q : Minkowski11) :
    CausalLE (e p) (e q) ↔ CausalLE p q := by
  rw [causalLE_iff_eq_or_future, causalLE_iff_eq_or_future]
  exact or_congr e.injective.eq_iff e.map_rel_iff

theorem causalAut_closed_diamond (e : CausalAut) (p q : Minkowski11) :
    e '' causalDiamond p q = causalDiamond (e p) (e q) := by
  ext z
  obtain ⟨w, rfl⟩ := e.surjective z
  rw [e.injective.mem_set_image]
  exact (and_congr (causalAut_closed_order e p w) (causalAut_closed_order e w q)).symm

/-! ## Recognizing light from the order inside a diamond -/

abbrev Grid := ℝ × ℝ

/-- The null coordinates are both future-increasing. -/
noncomputable def nullChart : Minkowski11 ≃ Grid where
  toFun p := (p.1 - p.2, p.1 + p.2)
  invFun p := ((p.1 + p.2) / 2, (p.2 - p.1) / 2)
  left_inv p := by ext <;> dsimp <;> ring
  right_inv p := by ext <;> dsimp <;> ring

theorem nullChart_order (p q : Minkowski11) :
    CausalLE p q ↔ nullChart p ≤ nullChart q := causalLE_plane_iff_null_coordinates p q

/-- Conjugating a causal bijection gives an automorphism of the product order. -/
noncomputable def gridAction (e : CausalAut) : Grid ≃o Grid where
  toEquiv := (nullChart.symm.trans e.toEquiv).trans nullChart
  map_rel_iff' := by
    intro p q
    change nullChart (e (nullChart.symm p)) ≤ nullChart (e (nullChart.symm q)) ↔ p ≤ q
    rw [← nullChart_order, causalAut_closed_order, nullChart_order]
    simp

@[simp] theorem gridAction_chart (e : CausalAut) (p : Minkowski11) :
    gridAction e (nullChart p) = nullChart (e p) := by simp [gridAction]

def Aligned (p q : Grid) : Prop := p.1 = q.1 ∨ p.2 = q.2

/-- The order-coordinate test agrees with the quadratic null cone, vertex included. -/
theorem null_iff_aligned (p q : Minkowski11) : Null (q - p) ↔ Aligned (nullChart p) (nullChart q) := by
  change eta (q - p) (q - p) = 0 ↔ p.1 - p.2 = q.1 - q.2 ∨ p.1 + p.2 = q.1 + q.2
  rw [eta_plane]
  simp only [Prod.fst_sub, Prod.snd_sub]
  have factor :
      - (q.1 - p.1) * (q.1 - p.1) + (q.2 - p.2) * (q.2 - p.2) =
        -((q.1 - q.2) - (p.1 - p.2)) * ((q.1 + q.2) - (p.1 + p.2)) := by ring
  rw [factor, mul_eq_zero, neg_eq_zero, sub_eq_zero, sub_eq_zero]
  exact or_congr eq_comm eq_comm

def BoxIsChain (p q : Grid) : Prop :=
  ∀ x ∈ Set.Icc p q, ∀ y ∈ Set.Icc p q, x ≤ y ∨ y ≤ x

/-- Opposite mixed corners are incomparable exactly when both coordinates advance. -/
theorem boxIsChain_iff_aligned {p q : Grid} (h : p ≤ q) : BoxIsChain p q ↔ Aligned p q := by
  constructor
  · intro chain
    let x : Grid := (p.1, q.2)
    let y : Grid := (q.1, p.2)
    have hx : x ∈ Set.Icc p q := ⟨⟨le_rfl, h.2⟩, ⟨h.1, le_rfl⟩⟩
    have hy : y ∈ Set.Icc p q := ⟨⟨h.1, le_rfl⟩, ⟨le_rfl, h.2⟩⟩
    rcases chain x hx y hy with k | k
    · exact Or.inr (le_antisymm h.2 k.2)
    · exact Or.inl (le_antisymm h.1 k.1)
  · intro same x hx y hy
    rcases same with u | v
    · have ex := le_antisymm (hx.2.1.trans_eq u.symm) hx.1.1
      have ey := le_antisymm (hy.2.1.trans_eq u.symm) hy.1.1
      rcases le_total x.2 y.2 with k | k
      · exact Or.inl ⟨(ex.trans ey.symm).le, k⟩
      · exact Or.inr ⟨(ey.trans ex.symm).le, k⟩
    · have ex := le_antisymm (hx.2.2.trans_eq v.symm) hx.1.2
      have ey := le_antisymm (hy.2.2.trans_eq v.symm) hy.1.2
      rcases le_total x.1 y.1 with k | k
      · exact Or.inl ⟨k, (ex.trans ey.symm).le⟩
      · exact Or.inr ⟨k, (ey.trans ex.symm).le⟩

/-- With ordered tips, linearity of the closed physical diamond detects a null displacement. -/
theorem null_iff_diamond_is_chain {p q : Minkowski11} (h : CausalLE p q) :
    Null (q - p) ↔ ∀ x ∈ causalDiamond p q, ∀ y ∈ causalDiamond p q, CausalLE x y ∨ CausalLE y x := by
  rw [null_iff_aligned, ← boxIsChain_iff_aligned ((nullChart_order p q).mp h)]
  have mem (x : Minkowski11) : x ∈ causalDiamond p q ↔ nullChart x ∈ Set.Icc (nullChart p) (nullChart q) :=
    and_congr (nullChart_order p x) (nullChart_order x q)
  constructor
  · intro chain x hx y hy
    exact (chain _ ((mem x).mp hx) _ ((mem y).mp hy)).imp
      (nullChart_order x y).mpr (nullChart_order y x).mpr
  · intro chain a ha b hb
    obtain ⟨x, rfl⟩ := nullChart.surjective a
    obtain ⟨y, rfl⟩ := nullChart.surjective b
    exact (chain x ((mem x).mpr ha) y ((mem y).mpr hb)).imp
      (nullChart_order x y).mp (nullChart_order y x).mp

theorem aligned_iff_order_test (p q : Grid) :
    Aligned p q ↔ (p ≤ q ∧ BoxIsChain p q) ∨ (q ≤ p ∧ BoxIsChain q p) := by
  constructor
  · intro h
    have cmp : p ≤ q ∨ q ≤ p := by
      rcases h with u | v
      · rcases le_total p.2 q.2 with k | k
        · exact Or.inl ⟨u.le, k⟩
        · exact Or.inr ⟨u.ge, k⟩
      · rcases le_total p.1 q.1 with k | k
        · exact Or.inl ⟨k, v.le⟩
        · exact Or.inr ⟨k, v.ge⟩
    rcases cmp with k | k
    · exact Or.inl ⟨k, (boxIsChain_iff_aligned k).2 h⟩
    · exact Or.inr ⟨k, (boxIsChain_iff_aligned k).2 (h.imp Eq.symm Eq.symm)⟩
  · rintro (⟨k, c⟩ | ⟨k, c⟩)
    · exact (boxIsChain_iff_aligned k).1 c
    · exact ((boxIsChain_iff_aligned k).1 c).imp Eq.symm Eq.symm

private theorem map_boxIsChain (g : Grid ≃o Grid) (p q : Grid) :
    BoxIsChain (g p) (g q) ↔ BoxIsChain p q := by
  constructor
  · intro h x hx y hy
    exact (h _ ⟨g.monotone hx.1, g.monotone hx.2⟩ _
      ⟨g.monotone hy.1, g.monotone hy.2⟩).imp g.le_iff_le.mp g.le_iff_le.mp
  · intro h x hx y hy
    obtain ⟨a, rfl⟩ := g.surjective x
    obtain ⟨b, rfl⟩ := g.surjective y
    exact (h a ⟨g.le_iff_le.mp hx.1, g.le_iff_le.mp hx.2⟩ b
      ⟨g.le_iff_le.mp hy.1, g.le_iff_le.mp hy.2⟩).imp g.le_iff_le.mpr g.le_iff_le.mpr

theorem map_aligned (g : Grid ≃o Grid) (p q : Grid) : Aligned (g p) (g q) ↔ Aligned p q := by
  rw [aligned_iff_order_test, aligned_iff_order_test p q, g.le_iff_le, g.le_iff_le,
    map_boxIsChain, map_boxIsChain]

theorem causalAut_null_iff (e : CausalAut) (p q : Minkowski11) :
    Null (e q - e p) ↔ Null (q - p) := by
  simpa only [null_iff_aligned, gridAction_chart] using
    map_aligned (gridAction e) (nullChart p) (nullChart q)

def vertical (a : ℝ) : Set Grid := {p | p.1 = a}
def horizontal (b : ℝ) : Set Grid := {p | p.2 = b}
def IsRuling (L : Set Grid) : Prop := (∃ a, L = vertical a) ∨ (∃ b, L = horizontal b)

/-- The intersection of the null cones of two distinct aligned events singles
out a whole affine line, extending in both directions beyond its anchors. -/
def commonCone (p q : Grid) : Set Grid := {z | Aligned p z ∧ Aligned q z}

private theorem cone_vertical {p q : Grid} (u : p.1 = q.1) (v : p.2 ≠ q.2) :
    commonCone p q = vertical p.1 := by
  ext z
  change ((_ ∨ _) ∧ (_ ∨ _)) ↔ z.1 = p.1
  constructor
  · rintro ⟨h | h, k | k⟩
    · exact h.symm
    · exact h.symm
    · exact k.symm.trans u.symm
    · exact (v (h.trans k.symm)).elim
  · intro h
    exact ⟨Or.inl h.symm, Or.inl (u.symm.trans h.symm)⟩

private theorem cone_horizontal {p q : Grid} (u : p.1 ≠ q.1) (v : p.2 = q.2) :
    commonCone p q = horizontal p.2 := by
  ext z
  change ((_ ∨ _) ∧ (_ ∨ _)) ↔ z.2 = p.2
  constructor
  · rintro ⟨h | h, k | k⟩
    · exact (u (h.trans k.symm)).elim
    · exact k.symm.trans v.symm
    · exact h.symm
    · exact h.symm
  · intro h
    exact ⟨Or.inr h.symm, Or.inr (v.symm.trans h.symm)⟩

theorem ruling_iff_commonCone (L : Set Grid) :
    IsRuling L ↔ ∃ p q : Grid, p ≠ q ∧ Aligned p q ∧ L = commonCone p q := by
  constructor
  · rintro (⟨a, rfl⟩ | ⟨b, rfl⟩)
    · refine ⟨(a, 0), (a, 1), ?_, Or.inl rfl,
        (cone_vertical (p := (a, 0)) (q := (a, 1)) rfl zero_ne_one).symm⟩
      exact fun h => zero_ne_one (congrArg Prod.snd h)
    · refine ⟨(0, b), (1, b), ?_, Or.inr rfl,
        (cone_horizontal (p := (0, b)) (q := (1, b)) zero_ne_one rfl).symm⟩
      exact fun h => zero_ne_one (congrArg Prod.fst h)
  · rintro ⟨p, q, ne, u | v, rfl⟩
    · exact Or.inl ⟨p.1, cone_vertical u (fun v => ne (Prod.ext u v))⟩
    · exact Or.inr ⟨p.2, cone_horizontal (fun u => ne (Prod.ext u v)) v⟩

private theorem image_commonCone (g : Grid ≃o Grid) (p q : Grid) :
    g '' commonCone p q = commonCone (g p) (g q) := by
  ext z
  obtain ⟨w, rfl⟩ := g.surjective z
  rw [g.injective.mem_set_image]
  exact (and_congr (map_aligned g p w) (map_aligned g q w)).symm

theorem image_ruling (g : Grid ≃o Grid) {L : Set Grid} (h : IsRuling L) : IsRuling (g '' L) := by
  obtain ⟨p, q, ne, align, rfl⟩ := (ruling_iff_commonCone L).mp h
  exact (ruling_iff_commonCone _).mpr ⟨g p, g q, g.injective.ne ne,
    (map_aligned g p q).mpr align, image_commonCone g p q⟩

/-- In physical coordinates these are precisely the lines of slope +1 or -1. -/
def IsLightlikeLine (L : Set Minkowski11) : Prop := IsRuling (nullChart '' L)

theorem causal_bijection_preserves_lightlike_lines (e : CausalAut) (L : Set Minkowski11) :
    IsLightlikeLine (e '' L) ↔ IsLightlikeLine L := by
  have forward (f : CausalAut) (S : Set Minkowski11) (h : IsLightlikeLine S) :
      IsLightlikeLine (f '' S) := by
    have im : gridAction f '' (nullChart '' S) = nullChart '' (f '' S) := by
      simp only [Set.image_image, gridAction_chart]
    change IsRuling (nullChart '' (f '' S))
    rw [← im]
    exact image_ruling (gridAction f) h
  refine ⟨fun h => ?_, forward e L⟩
  have back := forward e.symm (e '' L) h
  rwa [show e.symm '' (e '' L) = L from e.toEquiv.symm_image_image L] at back

/-! ## Global consistency of the two null families -/

private theorem vertical_ne_horizontal (a b : ℝ) : vertical a ≠ horizontal b := by
  intro h
  have hp : (a, b + 1) ∈ vertical a := rfl
  rw [h] at hp
  change b + 1 = b at hp
  linarith

private theorem different_images (g : Grid ≃o Grid) (a b : ℝ) :
    g '' vertical a ≠ g '' horizontal b :=
  fun h => vertical_ne_horizontal a b (g.injective.image_injective h)

/-- Two distinct rulings through a point have opposite directions. Fixing
one image direction therefore fixes the direction of every parallel line. -/
private theorem parallel_families (g : Grid ≃o Grid) {c : ℝ} (h : g '' vertical 0 = vertical c) :
    (∀ a, ∃ v, g '' vertical a = vertical v) ∧
    (∀ b, ∃ w, g '' horizontal b = horizontal w) := by
  have horizontal_images (b : ℝ) : ∃ w, g '' horizontal b = horizontal w := by
    rcases image_ruling g (L := horizontal b) (Or.inr ⟨b, rfl⟩) with ⟨v, hv⟩ | k
    · have h₁ : g (0, b) ∈ vertical c := h ▸ Set.mem_image_of_mem g (show (0, b) ∈ vertical 0 from rfl)
      have h₂ : g (0, b) ∈ vertical v := hv ▸ Set.mem_image_of_mem g (show (0, b) ∈ horizontal b from rfl)
      have cv : c = v := Eq.trans (Eq.symm h₁) h₂
      exact (different_images g 0 b (h.trans ((congrArg vertical cv).trans hv.symm))).elim
    · exact k
  refine ⟨?_, horizontal_images⟩
  intro a
  obtain ⟨w, hw⟩ := horizontal_images 0
  rcases image_ruling g (L := vertical a) (Or.inl ⟨a, rfl⟩) with k | ⟨v, hv⟩
  · exact k
  · have h₁ : g (a, 0) ∈ horizontal v := hv ▸ Set.mem_image_of_mem g (show (a, 0) ∈ vertical a from rfl)
    have h₂ : g (a, 0) ∈ horizontal w := hw ▸ Set.mem_image_of_mem g (show (a, 0) ∈ horizontal 0 from rfl)
    have vw : v = w := Eq.trans (Eq.symm h₁) h₂
    exact (different_images g a 0 (hv.trans ((congrArg horizontal vw).trans hw.symm))).elim

private noncomputable def axisIso (f : ℝ → ℝ) (ord : ∀ a b, f a ≤ f b ↔ a ≤ b)
    (onto : Function.Surjective f) : ℝ ≃o ℝ where
  toEquiv := Equiv.ofBijective f ⟨fun a b h => le_antisymm ((ord a b).mp h.le) ((ord b a).mp h.ge), onto⟩
  map_rel_iff' := ord _ _

private theorem factors_of_vertical (g : Grid ≃o Grid) {c : ℝ} (h : g '' vertical 0 = vertical c) :
    ∃ f k : ℝ ≃o ℝ, ∀ p : Grid, g p = (f p.1, k p.2) := by
  obtain ⟨hv, hh⟩ := parallel_families g h
  let f (a : ℝ) := (g (a, 0)).1
  let k (b : ℝ) := (g (0, b)).2
  have sep (a b : ℝ) : g (a, b) = (f a, k b) := by
    obtain ⟨v, ev⟩ := hv a
    obtain ⟨w, ew⟩ := hh b
    have x (y : ℝ) : g (a, y) ∈ vertical v :=
      ev ▸ Set.mem_image_of_mem g (show (a, y) ∈ vertical a from rfl)
    have y (x : ℝ) : g (x, b) ∈ horizontal w :=
      ew ▸ Set.mem_image_of_mem g (show (x, b) ∈ horizontal b from rfl)
    exact Prod.ext ((x b).trans (x 0).symm) ((y a).trans (y 0).symm)
  have fo (a b : ℝ) : f a ≤ f b ↔ a ≤ b := by
    have H := g.le_iff_le (x := (a, 0)) (y := (b, 0))
    rw [sep, sep] at H
    simpa [Prod.le_def] using H
  have ko (a b : ℝ) : k a ≤ k b ↔ a ≤ b := by
    have H := g.le_iff_le (x := (0, a)) (y := (0, b))
    rw [sep, sep] at H
    simpa [Prod.le_def] using H
  have fs (a : ℝ) : ∃ x, f x = a := by
    obtain ⟨⟨x, y⟩, e⟩ := g.surjective (a, 0)
    exact ⟨x, congrArg Prod.fst ((sep x y).symm.trans e)⟩
  have ks (b : ℝ) : ∃ y, k y = b := by
    obtain ⟨⟨x, y⟩, e⟩ := g.surjective (0, b)
    exact ⟨y, congrArg Prod.snd ((sep x y).symm.trans e)⟩
  exact ⟨axisIso f fo fs, axisIso k ko ks, fun p => sep p.1 p.2⟩

/-- The choice to interchange the two null coordinates is global. Within
each family the freedom is exactly one increasing bijection of the real line. -/
theorem grid_normal_form (g : Grid ≃o Grid) :
    (∃ f k : ℝ ≃o ℝ, ∀ p : Grid, g p = (f p.1, k p.2)) ∨
    (∃ f k : ℝ ≃o ℝ, ∀ p : Grid, g p = (k p.2, f p.1)) := by
  rcases image_ruling g (L := vertical 0) (Or.inl ⟨0, rfl⟩) with ⟨v, hv⟩ | ⟨w, hw⟩
  · exact Or.inl (factors_of_vertical g hv)
  · let swap : Grid ≃o Grid := OrderIso.prodComm
    have h : (g.trans swap) '' vertical 0 = vertical w := by
      change (swap ∘ g) '' vertical 0 = vertical w
      rw [Set.image_comp, hw]
      ext p
      constructor
      · rintro ⟨q, hq, rfl⟩
        exact hq
      · intro hp
        exact ⟨(p.2, p.1), hp, rfl⟩
    obtain ⟨f, k, hk⟩ := factors_of_vertical (g.trans swap) h
    exact Or.inr ⟨f, k, fun p => congrArg Prod.swap (hk p)⟩

private theorem future_iff_grid_lt (p q : Minkowski11) :
    CausalFuture p q ↔ nullChart p < nullChart q := by
  rw [lt_iff_le_and_ne, ← nullChart_order, nullChart.injective.ne_iff, causalLE_iff_eq_or_future]
  exact ⟨fun h => ⟨Or.inr h, fun e => causalFuture_irrefl q (e ▸ h)⟩,
    fun ⟨h, ne⟩ => h.resolve_left ne⟩

/-- Full classification in both directions, without a continuity or smoothness hypothesis. -/
theorem causal_bijection_normal_form (e : Minkowski11 ≃ Minkowski11) :
    (∀ p q, CausalFuture (e p) (e q) ↔ CausalFuture p q) ↔
    (∃ f k : ℝ ≃o ℝ, ∀ p, nullChart (e p) = (f (nullChart p).1, k (nullChart p).2)) ∨
    (∃ f k : ℝ ≃o ℝ, ∀ p, nullChart (e p) = (k (nullChart p).2, f (nullChart p).1)) := by
  constructor
  · intro h
    let A : CausalAut := { toEquiv := e, map_rel_iff' := h _ _ }
    rcases grid_normal_form (gridAction A) with ⟨f, k, eq⟩ | ⟨f, k, eq⟩
    · exact Or.inl ⟨f, k, fun p => (gridAction_chart A p).symm.trans (eq (nullChart p))⟩
    · exact Or.inr ⟨f, k, fun p => (gridAction_chart A p).symm.trans (eq (nullChart p))⟩
  · rintro (⟨f, k, h⟩ | ⟨f, k, h⟩) p q <;> rw [future_iff_grid_lt, future_iff_grid_lt, h, h]
    · exact (f.prodCongr k).lt_iff_lt
    · exact ((f.prodCongr k).trans OrderIso.prodComm).lt_iff_lt

/-- Forward preservation alone permits time dilation that sends a null step
strictly inside the future cone. Bijectivity does not repair the missing converse. -/
theorem one_way_bijection_loses_light :
    ∃ f : Minkowski11 ≃ Minkowski11, (∀ p q, CausalFuture p q → CausalFuture (f p) (f q)) ∧
      ∃ p q, CausalFuture p q ∧ Null (q - p) ∧ ¬ Null (f q - f p) := by
  let f : Minkowski11 ≃ Minkowski11 :=
    { toFun := fun p => (2 * p.1, p.2)
      invFun := fun p => (p.1 / 2, p.2)
      left_inv := fun p => Prod.ext (by dsimp; ring) rfl
      right_inv := fun p => Prod.ext (by dsimp; ring) rfl }
  refine ⟨f, ?_, (0, 0), (1, 1), ?_⟩
  · intro p q h
    obtain ⟨ht, hs⟩ := (causalFuture_plane p q).mp h
    apply (causalFuture_plane _ _).mpr
    change 2 * p.1 < 2 * q.1 ∧ (q.2 - p.2) ^ 2 ≤ (2 * q.1 - 2 * p.1) ^ 2
    exact ⟨by linarith, by nlinarith [sq_nonneg (q.1 - p.1)]⟩
  · norm_num [causalFuture_plane, Null, eta_plane, f]

/-! ## Finite histograms and a collision with nonempty diamonds -/

section Counts

variable {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]

/-- Enumerate chains as actual lists. Length is measured in vertices, so
singletons and the empty chain have their own bins. -/
def chainWords : ℕ → Finset (List α)
  | 0 => {[]}
  | n + 1 => (chainWords n).biUnion fun w =>
      ((Finset.univ.filter fun a => (a :: w).IsChain r).image fun a => a :: w)

theorem mem_chainWords (n : ℕ) (w : List α) :
    w ∈ chainWords r n ↔ w.length = n ∧ w.IsChain r := by
  induction n generalizing w with
  | zero => cases w <;> simp [chainWords]
  | succ n ih =>
    simp only [chainWords, Finset.mem_biUnion, Finset.mem_image, Finset.mem_filter,
      Finset.mem_univ, true_and]
    constructor
    · rintro ⟨v, hv, a, hc, rfl⟩
      exact ⟨by simp [(ih v).mp hv |>.1], hc⟩
    · rintro ⟨hw, hc⟩
      cases w with
      | nil => simp at hw
      | cons a v =>
        have hn : v.length = n := Nat.succ.inj hw
        exact ⟨v, (ih v).mpr ⟨hn, (List.isChain_cons.mp hc).2⟩, a, hc, rfl⟩

def chainHistogram (n : ℕ) : ℕ := (chainWords r n).card

/-- Once a length is absent, every longer chain is absent as well. -/
theorem chainWords_empty_above {n : ℕ} (h : chainWords r n = ∅) (k : ℕ) :
    chainWords r (n + k) = ∅ := by
  induction k with
  | zero => exact h
  | succ k ih => simp [chainWords, ih]

def intervalPoints (x y : α) : Finset α := Finset.univ.filter fun z => r x z ∧ r z y

omit [DecidableEq α] in
theorem mem_intervalPoints {x y z : α} : z ∈ intervalPoints r x y ↔ z ∈ openDiamond r x y := by
  simp [intervalPoints, openDiamond]

/-- Only strictly related ordered tip pairs contribute, including covers at size zero. -/
def intervalAbundance (n : ℕ) : ℕ :=
  (Finset.univ.filter fun p : α × α => r p.1 p.2 ∧ (intervalPoints r p.1 p.2).card = n).card

omit [DecidableEq α] in
theorem intervalAbundance_above {n : ℕ} (h : Fintype.card α < n) : intervalAbundance r n = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  rintro p _ ⟨_, size⟩
  exact (Nat.not_le_of_gt h) (size ▸ Finset.card_le_univ (intervalPoints r p.1 p.2))

end Counts

/-- The two middle ranks form either one eight-cycle or two disjoint squares.
A shared bottom and top bound both orders. -/
inductive Wiring
  | cycle
  | squares
  deriving DecidableEq

namespace Wiring

/-- Labels 1 through 4 are lower middle events, 5 through 8 are upper
middle events. Incidence within these ranks is the only changing datum. -/
def edge (s : Wiring) (a b : Fin 10) : Bool :=
  decide (a < b) && (a == 0 || b == 9 ||
    (decide (a ≤ 4 ∧ 5 ≤ b) &&
      match s with
      | .cycle => b.val - 5 == a.val - 1 || b.val - 5 == a.val % 4
      | .squares => (a.val - 1) / 2 == (b.val - 5) / 2))

abbrev precedes (s : Wiring) (a b : Fin 10) : Prop := s.edge a b = true

def causet (s : Wiring) : CausalSet (Fin 10) where
  before := s.precedes
  irrefl := by cases s <;> decide
  trans := by cases s <;> decide
  finiteDiamond := fun _ _ => Set.toFinite _

/-- Event counts by chain length, including every nonsaturated chain. -/
def chainProfile : ℕ → ℕ
  | 0 => 1
  | 1 => 10
  | 2 => 25
  | 3 => 24
  | 4 => 8
  | _ => 0

/-- Every comparable pair contributes exactly once, classified by its open interior. -/
def intervalProfile (k : ℕ) : ℕ := if k = 0 then 16 else if k = 2 then 8 else if k = 8 then 1 else 0

private theorem small_chain_counts (s : Wiring) :
    ∀ i : Fin 5, chainHistogram s.precedes i.val = chainProfile i.val := by
  cases s <;> decide

private theorem no_five_chain (s : Wiring) : chainWords s.precedes 5 = ∅ := by
  cases s <;> decide

theorem chainHistogram_eq (s : Wiring) (k : ℕ) : chainHistogram s.precedes k = chainProfile k := by
  by_cases h : k < 5
  · exact small_chain_counts s ⟨k, h⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [chainHistogram, chainWords_empty_above _ (no_five_chain s) d, Finset.card_empty]
    rw [Nat.add_comm]
    rfl

private theorem small_interval_counts (s : Wiring) :
    ∀ i : Fin 11, intervalAbundance s.precedes i.val = intervalProfile i.val := by
  cases s <;> decide

theorem intervalAbundance_eq (s : Wiring) (k : ℕ) : intervalAbundance s.precedes k = intervalProfile k := by
  by_cases h : k < 11
  · exact small_interval_counts s ⟨k, h⟩
  · rw [intervalAbundance_above]
    · have h₀ : k ≠ 0 := by omega
      have h₂ : k ≠ 2 := by omega
      have h₈ : k ≠ 8 := by omega
      simp [intervalProfile, h₀, h₂, h₈]
    · simpa using Nat.lt_of_succ_le (Nat.le_of_not_gt h)

end Wiring

/-- All chains between specified tips, including chains that skip ranks. -/
def endpointCount {α : Type*} [Fintype α] [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (a b : α) (k : ℕ) : ℕ :=
  ((chainWords r k).filter fun w => w.head? = some a ∧ w.getLast? = some b).card

/-- In both examples the entire chain spectrum between two related tips
is a function of their interval size alone. -/
def endpointProfile (size : ℕ) : ℕ → ℕ
  | 2 => 1
  | 3 => size
  | 4 => if size = 8 then 8 else 0
  | _ => 0

private theorem small_endpoint_counts (s : Wiring) :
    ∀ k : Fin 5, ∀ a b, s.precedes a b →
      endpointCount s.precedes a b k.val = endpointProfile (intervalPoints s.precedes a b).card k.val := by
  cases s <;> decide

theorem Wiring.endpointCount_eq (s : Wiring) {a b : Fin 10} (h : s.precedes a b) (k : ℕ) :
    endpointCount s.precedes a b k = endpointProfile (intervalPoints s.precedes a b).card k := by
  by_cases hk : k < 5
  · exact small_endpoint_counts s ⟨k, hk⟩ a b h
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt hk)
    rw [endpointCount, chainWords_empty_above _ (Wiring.no_five_chain s) d, Finset.filter_empty,
      Finset.card_empty, Nat.add_comm]
    rfl

/-- Longest chains have two, three or four vertices. Knowing their length
jointly with the interval size still leaves the incidence ambiguity. -/
theorem Wiring.longest_chain_between (s : Wiring) {a b : Fin 10} (h : s.precedes a b) :
    let n := (intervalPoints s.precedes a b).card
    IsGreatest {k | 0 < endpointCount s.precedes a b k} (if n = 8 then 4 else if n = 0 then 2 else 3) := by
  simp_rw [s.endpointCount_eq h]
  generalize (intervalPoints s.precedes a b).card = n
  constructor
  · change 0 < endpointProfile n (if n = 8 then 4 else if n = 0 then 2 else 3)
    split_ifs <;> simp_all [endpointProfile]
    omega
  · intro k hk
    change 0 < endpointProfile n k at hk
    match k with
    | 0 | 1 | 2 | 3 | 4 | k + 5 =>
      split_ifs <;> simp_all [endpointProfile]

/-- Four events span two incomparable pairs with all four cross incidences.
The incomparability and distinctness tests exclude the common tips. -/
def Incomparable {α : Type*} (r : α → α → Prop) (a b : α) :=
  a ≠ b ∧ ¬ r a b ∧ ¬ r b a

def HasSquare {α : Type*} (r : α → α → Prop) : Prop :=
  ∃ a b c d, Incomparable r a b ∧ Incomparable r c d ∧ r a c ∧ r a d ∧ r b c ∧ r b d

theorem map_hasSquare {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (h : HasSquare r) : HasSquare s := by
  have inc {a b} (k : Incomparable r a b) : Incomparable s (e a) (e b) :=
    ⟨e.injective.ne k.1, fun t => k.2.1 (e.map_rel_iff.mp t), fun t => k.2.2 (e.map_rel_iff.mp t)⟩
  obtain ⟨a, b, c, d, ab, cd, ac, ad, bc, bd⟩ := h
  exact ⟨e a, e b, e c, e d, inc ab, inc cd, e.map_rel_iff.mpr ac, e.map_rel_iff.mpr ad,
    e.map_rel_iff.mpr bc, e.map_rel_iff.mpr bd⟩

theorem hasSquare_dual {α : Type*} {r : α → α → Prop} (h : HasSquare r) :
    HasSquare (fun a b => r b a) := by
  obtain ⟨a, b, c, d, ab, cd, ac, ad, bc, bd⟩ := h
  exact ⟨c, d, a, b, ⟨cd.1, cd.2.2, cd.2.1⟩, ⟨ab.1, ab.2.2, ab.2.1⟩, ac, bc, ad, bd⟩

private theorem squares_have_square : HasSquare Wiring.squares.precedes := by
  exact ⟨1, 2, 5, 6, by unfold Incomparable; decide, by unfold Incomparable; decide,
    by decide, by decide, by decide, by decide⟩

private theorem cycle_has_no_square : ¬ HasSquare Wiring.cycle.precedes := by
  unfold HasSquare Incomparable
  decide

/-- The two spectra agree at every length and every interval size.
Even forgetting the direction of time cannot identify the two inputs. -/
theorem same_abundance_non_isomorphic :
    ∃ A B : CausalSet (Fin 10), ∃ (_ : DecidableRel A.before) (_ : DecidableRel B.before),
      (∀ k, chainHistogram A.before k = chainHistogram B.before k) ∧
      (∀ k, intervalAbundance A.before k = intervalAbundance B.before k) ∧
      IsEmpty (A.before ≃r B.before) ∧ IsEmpty (A.before ≃r (fun x y => B.before y x)) := by
  refine ⟨Wiring.squares.causet, Wiring.cycle.causet, (inferInstance : DecidableRel Wiring.squares.precedes),
    (inferInstance : DecidableRel Wiring.cycle.precedes), ?_, ?_, ⟨?_⟩, ⟨?_⟩⟩
  · intro k
    exact (Wiring.chainHistogram_eq .squares k).trans (Wiring.chainHistogram_eq .cycle k).symm
  · intro k
    exact (Wiring.intervalAbundance_eq .squares k).trans (Wiring.intervalAbundance_eq .cycle k).symm
  · exact fun e => cycle_has_no_square (map_hasSquare e squares_have_square)
  · exact fun e => cycle_has_no_square (hasSquare_dual (map_hasSquare e squares_have_square))

/-! ## The first ambiguous balanced wiring of degree two -/

abbrev Incidence (n : ℕ) := Fin n → Fin n → Bool

def TwoRegular {n : ℕ} (r : Incidence n) : Prop :=
  (∀ i, (Finset.univ.filter fun j => r i j = true).card = 2) ∧
  (∀ j, (Finset.univ.filter fun i => r i j = true).card = 2)

def Relabels {n : ℕ} (r s : Incidence n) : Prop :=
  ∃ rows cols : Equiv.Perm (Fin n), ∀ i j, r i j = s (rows i) (cols j)

private theorem missing_one (f : Fin 3 → Bool)
    (h : (Finset.univ.filter fun j => f j = true).card = 2) : ∃! j, f j = false := by
  have total := Finset.card_filter_add_card_filter_not (s := Finset.univ) (fun j => f j = true)
  rw [h, Finset.card_univ, Fintype.card_fin] at total
  have one : (Finset.univ.filter fun j => ¬ f j = true).card = 1 := by omega
  simpa using Finset.card_eq_one_iff_existsUnique.mp one

/-- With three events in each rank, the missing incidences form a perfect matching. -/
private theorem missing_permutation (r : Incidence 3) (h : TwoRegular r) :
    ∃ m : Equiv.Perm (Fin 3), ∀ i j, r i j = false ↔ j = m i := by
  have rows (i : Fin 3) := missing_one (r i) (h.1 i)
  choose f missing unique using rows
  have inj : Function.Injective f := by
    intro i j e
    obtain ⟨a, _, only⟩ := missing_one (fun k => r k (f i)) (h.2 (f i))
    exact (only i (missing i)).trans (only j (e ▸ missing j)).symm
  exact ⟨Equiv.ofBijective f ⟨inj, Finite.surjective_of_injective inj⟩,
    fun i j => ⟨unique i j, fun e => e ▸ missing i⟩⟩

theorem relabels_of_small {n : ℕ} (hn : n < 4) (r s : Incidence n)
    (hr : TwoRegular r) (hs : TwoRegular s) : Relabels r s := by
  by_cases three : n = 3
  · subst n
    obtain ⟨f, hf⟩ := missing_permutation r hr
    obtain ⟨g, hg⟩ := missing_permutation s hs
    let e := f.symm.trans g
    refine ⟨Equiv.refl _, e, ?_⟩
    intro i j
    have same : r i j = false ↔ s i (e j) = false := by
      rw [hf, hg, show e j = g (f.symm j) from rfl, g.injective.eq_iff, f.symm_apply_eq]
    cases h₁ : r i j <;> cases h₂ : s i (e j) <;> simp_all
  · have full (t : Incidence n) (ht : TwoRegular t) (i j : Fin n) : t i j = true := by
      let row := Finset.univ.filter fun k => t i k = true
      have size : row.card = 2 := ht.1 i
      have bound := Finset.card_le_univ row
      rw [Fintype.card_fin] at bound
      have all := row.eq_univ_of_card (by rw [size, Fintype.card_fin]; omega)
      have hj : j ∈ row := all ▸ Finset.mem_univ j
      exact (Finset.mem_filter.mp hj).2
    exact ⟨Equiv.refl _, Equiv.refl _, fun i j => (full r hr i j).trans (full s hs i j).symm⟩

def Wiring.middle (s : Wiring) : Incidence 4 := fun i j =>
  s.edge ⟨i.val + 1, by omega⟩ ⟨j.val + 5, by omega⟩

theorem Wiring.twoRegular_middle (s : Wiring) : TwoRegular s.middle := by
  unfold TwoRegular
  cases s <;> decide

private theorem middle_not_relabelable : ¬ Relabels Wiring.squares.middle Wiring.cycle.middle := by
  have unique_overlap : ∀ a b c d : Fin 4, a ≠ b → c ≠ d →
      Wiring.cycle.middle a c = true → Wiring.cycle.middle a d = true →
      Wiring.cycle.middle b c = true → Wiring.cycle.middle b d = true → False := by decide
  rintro ⟨rows, cols, h⟩
  exact unique_overlap (rows 0) (rows 1) (cols 0) (cols 1)
    (rows.injective.ne (by decide)) (cols.injective.ne (by decide))
    ((h 0 0).symm.trans (by decide)) ((h 0 1).symm.trans (by decide))
    ((h 1 0).symm.trans (by decide)) ((h 1 1).symm.trans (by decide))

/-- Four events per middle rank are necessary and sufficient for two
inequivalent balanced degree-two incidence matrices. The attaining matrices
are the very ones used for the histogram collision. -/
theorem first_inequivalent_regular_wirings :
    IsLeast {n : ℕ | ∃ r s : Incidence n, TwoRegular r ∧ TwoRegular s ∧ ¬ Relabels r s} 4 := by
  refine ⟨⟨Wiring.squares.middle, Wiring.cycle.middle, Wiring.twoRegular_middle _,
    Wiring.twoRegular_middle _, middle_not_relabelable⟩, ?_⟩
  rintro n ⟨r, s, hr, hs, ne⟩
  exact le_of_not_gt fun h => ne (relabels_of_small h r s hr hs)


/- Check private helpers and generated theorems as well as public statements. -/
run_cmd do
  let locals := (← Lean.getEnv).constants.map₂
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless locals.contains ``same_abundance_non_isomorphic do
    throwError "Missing finite reconstruction witness"
  let mut count : Nat := 0
  for (name, info) in locals.toList do
    if info.isTheorem then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do throwError "{name} depends on {dep}"
      count := count + 1
  Lean.logInfo m!"Checked the transitive foundations of {count} local theorems."

end DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
