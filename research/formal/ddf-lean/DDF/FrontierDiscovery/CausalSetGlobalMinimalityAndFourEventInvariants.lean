import DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
import Mathlib

/-!
# Global Minimality Hierarchy for Bounded Causal Set Reconstruction

This module establishes the exact global minimality thresholds for finite
bounded causal set reconstruction from chain, interval, antichain, degree,
and induced three-event subposet invariants, together with four-event crown
separation at the exact threshold `n = 8`.

Main results:
1. Every bounded causal set on `n <= 6` events is uniquely determined up to
   order-isomorphism or time-reversal (`IsoOrDual`) by `(chainHistogram,
   intervalAbundance)` alone.
2. At `n = 7`, the explicit graded bounded pair `P7a` and `P7b` (height `4`)
   has identical `chainHistogram` and `intervalAbundance`, is neither
   order-isomorphic nor time-dual, and is the unique such collision up to
   isomorphism and time-reversal. Thus `n = 7` is the exact global minimum
   (`IsLeast`) for `(chainHistogram, intervalAbundance)` ambiguity.
3. For all `n <= 7`, adding any one of `antichainHistogram`, undirected
   `degreeProfile`, or undirected three-event subposet counts restores unique
   determination up to `IsoOrDual`; moreover, `(chainHistogram,
   intervalAbundance, degreeProfile)` (and hence the full five-invariant tuple)
   determines every bounded causal set on `n <= 7` up to strict
   order-isomorphism without time-reversal ambiguity.
4. At `n = 8`, the explicit graded bounded pair `P8a` and `P8b` (height `3`)
   agrees on `chainHistogram`, `intervalAbundance`, `antichainHistogram`,
   the full `degreeProfile`, and every induced three-event subposet count
   (`Subposet3`), yet is neither order-isomorphic nor time-dual, separated by
   the four-event square/crown (`HasSquare`, `squareCount`: `0` vs `1`).
   Thus `n = 8` is the exact global minimum (`IsLeast`) for five-invariant
   ambiguity (both up to strict isomorphism and up to `IsoOrDual`).
-/

namespace DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness

/-! ## Section 1: Bounded causal sets, time-reversal, and gradedness -/

/-- Time-reversal (order dual) of a binary relation. -/
def flipRel {α : Type*} (r : α → α → Prop) : α → α → Prop :=
  fun a b => r b a

instance flipRel_decidable {α : Type*} (r : α → α → Prop) [DecidableRel r] :
    DecidableRel (flipRel r) :=
  fun a b => inferInstanceAs (Decidable (r b a))

/-- Equivalence of relations up to order-isomorphism or time-reversal. -/
def IsoOrDual {α β : Type*} (r : α → α → Prop) (s : β → β → Prop) : Prop :=
  Nonempty (r ≃r s) ∨ Nonempty (r ≃r flipRel s)

/-- Order-isomorphism transfers to time-reversed relations. -/
def relIsoFlip {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) : flipRel r ≃r flipRel s where
  toEquiv := e.toEquiv
  map_rel_iff' := @fun _ _ => e.map_rel_iff

/-- Double time-reversal is the original relation. -/
def relIsoFlipFlip {α : Type*} (r : α → α → Prop) : flipRel (flipRel r) ≃r r where
  toEquiv := Equiv.refl α
  map_rel_iff' := Iff.rfl

theorem IsoOrDual.refl {α : Type*} (r : α → α → Prop) : IsoOrDual r r :=
  Or.inl ⟨RelIso.refl r⟩

theorem IsoOrDual.symm {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (h : IsoOrDual r s) : IsoOrDual s r := by
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨e.symm⟩
  · obtain ⟨e⟩ := h
    exact Or.inr ⟨(relIsoFlipFlip s).symm.trans (relIsoFlip e.symm)⟩

theorem IsoOrDual.trans {α β γ : Type*}
    {r : α → α → Prop} {s : β → β → Prop} {t : γ → γ → Prop}
    (h1 : IsoOrDual r s) (h2 : IsoOrDual s t) : IsoOrDual r t := by
  rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2
  · obtain ⟨e1⟩ := h1; obtain ⟨e2⟩ := h2
    exact Or.inl ⟨e1.trans e2⟩
  · obtain ⟨e1⟩ := h1; obtain ⟨e2⟩ := h2
    exact Or.inr ⟨e1.trans e2⟩
  · obtain ⟨e1⟩ := h1; obtain ⟨e2⟩ := h2
    exact Or.inr ⟨e1.trans (relIsoFlip e2)⟩
  · obtain ⟨e1⟩ := h1; obtain ⟨e2⟩ := h2
    exact Or.inl ⟨e1.trans ((relIsoFlip e2).trans (relIsoFlipFlip t))⟩

/-- A bounded causal set has a unique minimum `bot` and a unique maximum `top`. -/
structure BoundedCausalSet (α : Type*) extends CausalSet α where
  bot : α
  top : α
  bot_before : ∀ x, x ≠ bot → before bot x
  before_top : ∀ x, x ≠ top → before x top

theorem BoundedCausalSet.bot_unique {α : Type*} (C : BoundedCausalSet α) {x : α}
    (hx : ∀ y, y ≠ x → C.before x y) : x = C.bot := by
  by_contra hne
  exact C.asymm (C.bot_before x hne) (hx C.bot (Ne.symm hne))

theorem BoundedCausalSet.top_unique {α : Type*} (C : BoundedCausalSet α) {x : α}
    (hx : ∀ y, y ≠ x → C.before y x) : x = C.top := by
  by_contra hne
  exact C.asymm (C.before_top x hne) (hx C.top (Ne.symm hne))

theorem BoundedCausalSet.bot_ne_top_of_nontrivial {α : Type*} (C : BoundedCausalSet α)
    (h : ∃ x : α, x ≠ C.bot) : C.bot ≠ C.top := by
  intro heq
  obtain ⟨x, hx⟩ := h
  have h1 : C.before C.bot x := C.bot_before x hx
  have h2 : C.before x C.bot := heq ▸ C.before_top x (heq ▸ hx)
  exact C.asymm h1 h2

/-- A bounded causal set is graded of height `h` if there is a rank function
sending `bot` to `0`, `top` to `h`, and increasing by `1` across every cover. -/
def IsGraded {α : Type*} (C : BoundedCausalSet α) (h : ℕ) : Prop :=
  ∃ rank : α → ℕ,
    rank C.bot = 0 ∧
    rank C.top = h ∧
    ∀ a b, C.toCausalSet.Link a b → rank b = rank a + 1

/-! ## Section 2: Structural invariants and isomorphism/duality invariance -/

/-- A subset is an antichain when no two elements are strictly related. -/
def IsAntichain {α : Type*} (r : α → α → Prop) (s : Finset α) : Prop :=
  ∀ a ∈ s, ∀ b ∈ s, ¬ r a b

instance isAntichain_decidable {α : Type*} (r : α → α → Prop) [DecidableRel r] (s : Finset α) :
    Decidable (IsAntichain r s) :=
  inferInstanceAs (Decidable (∀ a ∈ s, ∀ b ∈ s, ¬ r a b))

/-- Number of antichains of cardinality `k`. -/
def antichainHistogram {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (k : ℕ) : ℕ :=
  ((Finset.powersetCard k (Finset.univ : Finset α)).filter (IsAntichain r)).card

/-- Out-degree (future cardinality) of an event. -/
def outDeg {α : Type*} [Fintype α] (r : α → α → Prop) [DecidableRel r] (x : α) : ℕ :=
  (Finset.univ.filter fun y => r x y).card

/-- In-degree (past cardinality) of an event. -/
def inDeg {α : Type*} [Fintype α] (r : α → α → Prop) [DecidableRel r] (x : α) : ℕ :=
  (Finset.univ.filter fun y => r y x).card

/-- Full degree profile: the multiset of `(outDeg, inDeg)` pairs across all events. -/
def degreeProfile {α : Type*} [Fintype α] (r : α → α → Prop) [DecidableRel r] :
    Multiset (ℕ × ℕ) :=
  (Finset.univ : Finset α).val.map fun x => (outDeg r x, inDeg r x)

/-- Time-reversed degree profile obtained by swapping `(outDeg, inDeg)`. -/
def dualDegreeProfile (m : Multiset (ℕ × ℕ)) : Multiset (ℕ × ℕ) :=
  m.map Prod.swap

/-- The five isomorphism classes of three-element strict partial orders. -/
inductive Subposet3
  | antichain3
  | chain2Plus1
  | vee
  | wedge
  | chain3
  deriving DecidableEq

/-- Time-reversal action on the five three-event poset types. -/
def Subposet3.dual : Subposet3 → Subposet3
  | .antichain3 => .antichain3
  | .chain2Plus1 => .chain2Plus1
  | .vee => .wedge
  | .wedge => .vee
  | .chain3 => .chain3

/-- Canonical `Fin 3` relation for each three-event poset type. -/
def Subposet3.rel : Subposet3 → Fin 3 → Fin 3 → Prop
  | .antichain3 => fun _ _ => False
  | .chain2Plus1 => fun a b => a = 0 ∧ b = 1
  | .vee => fun a b => a = 0 ∧ (b = 1 ∨ b = 2)
  | .wedge => fun a b => (a = 0 ∨ a = 1) ∧ b = 2
  | .chain3 => fun a b => a < b

/-- Number of strictly comparable ordered pairs inside a finite subset. -/
def subsetEdgeCount {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (s : Finset α) : ℕ :=
  ((s ×ˢ s).filter fun p => r p.1 p.2).card

/-- Decidable classifier for the five induced three-event subposet types. -/
def IsSubposet3Type {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (t : Subposet3) (s : Finset α) : Prop :=
  match t with
  | .antichain3 => subsetEdgeCount r s = 0
  | .chain2Plus1 => subsetEdgeCount r s = 1
  | .vee => subsetEdgeCount r s = 2 ∧ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, b ≠ c ∧ r a b ∧ r a c
  | .wedge => subsetEdgeCount r s = 2 ∧ ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, a ≠ b ∧ r a c ∧ r b c
  | .chain3 => subsetEdgeCount r s = 3

instance isSubposet3Type_decidable {α : Type*} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (t : Subposet3) (s : Finset α) :
    Decidable (IsSubposet3Type r t s) := by
  cases t <;> unfold IsSubposet3Type <;> infer_instance

/-- Count of three-event subsets inducing subposet type `t`. -/
def subposet3Count {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (t : Subposet3) : ℕ :=
  ((Finset.powersetCard 3 (Finset.univ : Finset α)).filter (IsSubposet3Type r t)).card

/-- Four-event subset inducing the crown/square `K_{2,2}` poset. -/
def IsSquareSubset {α : Type*} [DecidableEq α] (r : α → α → Prop) [DecidableRel r]
    (s : Finset α) : Prop :=
  s.card = 4 ∧
  ∃ a ∈ s, ∃ b ∈ s, ∃ c ∈ s, ∃ d ∈ s,
    Incomparable r a b ∧ Incomparable r c d ∧ r a c ∧ r a d ∧ r b c ∧ r b d

instance isSquareSubset_decidable {α : Type*} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (s : Finset α) :
    Decidable (IsSquareSubset r s) := by
  unfold IsSquareSubset Incomparable
  infer_instance

/-- Count of four-event subsets inducing the square/crown poset. -/
def squareCount {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] : ℕ :=
  ((Finset.powersetCard 4 (Finset.univ : Finset α)).filter (IsSquareSubset r)).card

/-! ### Invariance theorems for all five invariants and the four-event square -/

private theorem isChain_map_relIso {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (w : List α) : (w.map e).IsChain s ↔ w.IsChain r := by
  induction w with
  | nil => simp
  | cons a tl ih =>
    cases tl with
    | nil => simp
    | cons b rest =>
      simp only [List.map_cons, List.isChain_cons_cons, e.map_rel_iff]
      exact and_congr Iff.rfl ih

private theorem isChain_reverse_flip {α : Type*} (r : α → α → Prop) (w : List α) :
    w.reverse.IsChain r ↔ w.IsChain (flipRel r) := by
  rw [List.isChain_reverse]
  rfl

theorem chainHistogram_congr {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (k : ℕ) : chainHistogram r k = chainHistogram s k := by
  unfold chainHistogram
  refine Finset.card_bij (fun w _ => w.map e) ?_ ?_ ?_
  · intro w hw
    rw [mem_chainWords] at hw ⊢
    exact ⟨by simp [hw.1], (isChain_map_relIso e w).mpr hw.2⟩
  · intro w1 _ w2 _ h
    exact List.map_injective_iff.mpr e.injective h
  · intro v hv
    refine ⟨v.map e.symm, ?_, ?_⟩
    · rw [mem_chainWords] at hv ⊢
      exact ⟨by simp [hv.1], (isChain_map_relIso e.symm v).mpr hv.2⟩
    · simp [List.map_map]

theorem chainHistogram_flip {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (k : ℕ) :
    chainHistogram (flipRel r) k = chainHistogram r k := by
  unfold chainHistogram
  refine Finset.card_bij (fun w _ => w.reverse) ?_ ?_ ?_
  · intro w hw
    rw [mem_chainWords] at hw ⊢
    exact ⟨by simp [hw.1], (isChain_reverse_flip r w).mpr hw.2⟩
  · intro w1 _ w2 _ h
    exact List.reverse_injective h
  · intro v hv
    refine ⟨v.reverse, ?_, List.reverse_reverse v⟩
    rw [mem_chainWords] at hv ⊢
    exact ⟨by simp [hv.1], (isChain_reverse_flip r v.reverse).mp (by simpa using hv.2)⟩

private theorem intervalPoints_card_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (x y : α) :
    (intervalPoints r x y).card = (intervalPoints s (e x) (e y)).card := by
  refine Finset.card_bij (fun z _ => e z) ?_ ?_ ?_
  · intro z hz
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact ⟨e.map_rel_iff.mpr hz.1, e.map_rel_iff.mpr hz.2⟩
  · intro z1 _ z2 _ h
    exact e.injective h
  · intro w hw
    refine ⟨e.symm w, ?_, e.apply_symm_apply w⟩
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and] at hw ⊢
    exact ⟨e.map_rel_iff.mp (by simpa using hw.1), e.map_rel_iff.mp (by simpa using hw.2)⟩

theorem intervalAbundance_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (k : ℕ) : intervalAbundance r k = intervalAbundance s k := by
  unfold intervalAbundance
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨e.map_rel_iff.mpr hp.1, (intervalPoints_card_congr e p.1 p.2).symm.trans hp.2⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
  · intro q hq
    refine ⟨(e.symm q.1, e.symm q.2), ?_, Prod.ext (e.apply_symm_apply q.1) (e.apply_symm_apply q.2)⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    refine ⟨e.map_rel_iff.mp (by simpa using hq.1), ?_⟩
    rw [intervalPoints_card_congr e, e.apply_symm_apply, e.apply_symm_apply]
    exact hq.2

theorem intervalAbundance_flip {α : Type*} [Fintype α]
    (r : α → α → Prop) [DecidableRel r] (k : ℕ) :
    intervalAbundance (flipRel r) k = intervalAbundance r k := by
  unfold intervalAbundance
  have hpts : ∀ x y : α, intervalPoints (flipRel r) x y = intervalPoints r y x := by
    intro x y
    ext z
    simp [intervalPoints, flipRel, and_comm]
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
    exact ⟨hp.1, by simpa [hpts] using hp.2⟩
  · intro p1 _ p2 _ h
    exact Prod.swap_injective h
  · intro q hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hq ⊢
    exact ⟨hq.1, by simpa [hpts] using hq.2⟩

private theorem finset_map_relIso_symm {α β : Type*} {r : α → α → Prop} {s : β → β → Prop}
    (e : r ≃r s) (v : Finset β) :
    (v.map e.symm.toEquiv.toEmbedding).map e.toEquiv.toEmbedding = v := by
  ext y
  simp only [Finset.mem_map, Equiv.toEmbedding_apply]
  constructor
  · rintro ⟨x, ⟨z, hz, rfl⟩, rfl⟩
    simpa using hz
  · intro hy
    exact ⟨e.symm y, ⟨y, hy, rfl⟩, e.apply_symm_apply y⟩

theorem antichainHistogram_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (k : ℕ) : antichainHistogram r k = antichainHistogram s k := by
  unfold antichainHistogram
  refine Finset.card_bij (fun u _ => u.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hu ⊢
    refine ⟨by simpa using hu.1, ?_⟩
    intro a ha b hb hrel
    rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact hu.2 x hx y hy (e.map_rel_iff.mp hrel)
  · intro u1 _ u2 _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro v hv
    refine ⟨v.map e.symm.toEquiv.toEmbedding, ?_, finset_map_relIso_symm e v⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hv ⊢
    refine ⟨by simpa using hv.1, ?_⟩
    intro a ha b hb hrel
    rcases Finset.mem_map.mp ha with ⟨x, hx, rfl⟩
    rcases Finset.mem_map.mp hb with ⟨y, hy, rfl⟩
    exact hv.2 x hx y hy (by simpa using e.map_rel_iff.mpr hrel)

theorem antichainHistogram_flip {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (k : ℕ) :
    antichainHistogram (flipRel r) k = antichainHistogram r k := by
  unfold antichainHistogram
  congr 1
  ext u
  simp only [Finset.mem_filter, IsAntichain, flipRel]
  exact and_congr Iff.rfl ⟨fun h a ha b hb => h b hb a ha, fun h a ha b hb => h b hb a ha⟩

theorem antichainHistogram_above {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] {k : ℕ} (h : Fintype.card α < k) :
    antichainHistogram r k = 0 := by
  unfold antichainHistogram
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro s hs _
  have hc := (Finset.mem_powersetCard.mp hs).2
  have hle : s.card ≤ Fintype.card α := Finset.card_le_univ s
  omega

theorem outDeg_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (x : α) : outDeg r x = outDeg s (e x) := by
  unfold outDeg
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact e.map_rel_iff.mpr hy
  · intro y1 _ y2 _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact e.map_rel_iff.mp (by simpa using hz)

theorem inDeg_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (x : α) : inDeg r x = inDeg s (e x) := by
  unfold inDeg
  refine Finset.card_bij (fun y _ => e y) ?_ ?_ ?_
  · intro y hy
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hy ⊢
    exact e.map_rel_iff.mpr hy
  · intro y1 _ y2 _ h
    exact e.injective h
  · intro z hz
    refine ⟨e.symm z, ?_, e.apply_symm_apply z⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hz ⊢
    exact e.map_rel_iff.mp (by simpa using hz)

theorem degreeProfile_congr {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) : degreeProfile r = degreeProfile s := by
  unfold degreeProfile
  have huniv : (Finset.univ : Finset β).val = (Finset.univ : Finset α).val.map e.toEquiv := by
    have hfin : (Finset.univ : Finset β) = (Finset.univ : Finset α).map e.toEquiv.toEmbedding := by
      ext y
      simp only [Finset.mem_univ, Finset.mem_map, Equiv.toEmbedding_apply, true_and, true_iff]
      exact ⟨e.symm y, e.apply_symm_apply y⟩
    rw [hfin]
    rfl
  rw [huniv, Multiset.map_map]
  refine Multiset.map_congr rfl ?_
  intro x _
  exact Prod.ext (outDeg_congr e x) (inDeg_congr e x)

theorem degreeProfile_flip {α : Type*} [Fintype α]
    (r : α → α → Prop) [DecidableRel r] :
    degreeProfile (flipRel r) = dualDegreeProfile (degreeProfile r) := by
  unfold degreeProfile dualDegreeProfile
  rw [Multiset.map_map]
  rfl

private theorem subsetEdgeCount_map {α β : Type*} [DecidableEq α] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (u : Finset α) :
    subsetEdgeCount r u = subsetEdgeCount s (u.map e.toEquiv.toEmbedding) := by
  unfold subsetEdgeCount
  refine Finset.card_bij (fun p _ => (e p.1, e p.2)) ?_ ?_ ?_
  · intro p hp
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.toEmbedding_apply] at hp ⊢
    exact ⟨⟨⟨p.1, hp.1.1, rfl⟩, ⟨p.2, hp.1.2, rfl⟩⟩, e.map_rel_iff.mpr hp.2⟩
  · intro p1 _ p2 _ h
    exact Prod.ext (e.injective (Prod.mk.inj h).1) (e.injective (Prod.mk.inj h).2)
  · intro q hq
    rcases q with ⟨q1, q2⟩
    simp only [Finset.mem_filter, Finset.mem_product, Finset.mem_map,
      Equiv.toEmbedding_apply] at hq
    rcases hq.1.1 with ⟨a, ha, rfl⟩
    rcases hq.1.2 with ⟨b, hb, rfl⟩
    refine ⟨(a, b), ?_, rfl⟩
    simp only [Finset.mem_filter, Finset.mem_product]
    exact ⟨⟨ha, hb⟩, e.map_rel_iff.mp hq.2⟩

private theorem subsetEdgeCount_flip {α : Type*} [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (u : Finset α) :
    subsetEdgeCount (flipRel r) u = subsetEdgeCount r u := by
  unfold subsetEdgeCount
  refine Finset.card_bij (fun p _ => p.swap) ?_ ?_ ?_
  · intro p hp
    rw [Finset.mem_filter, Finset.mem_product] at hp ⊢
    exact ⟨⟨hp.1.2, hp.1.1⟩, hp.2⟩
  · intro p1 _ p2 _ h
    exact Prod.swap_injective h
  · intro q hq
    refine ⟨q.swap, ?_, Prod.swap_swap q⟩
    rw [Finset.mem_filter, Finset.mem_product] at hq ⊢
    exact ⟨⟨hq.1.2, hq.1.1⟩, hq.2⟩

theorem subposet3Count_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) (t : Subposet3) : subposet3Count r t = subposet3Count s t := by
  have htype : ∀ u : Finset α,
      IsSubposet3Type r t u ↔ IsSubposet3Type s t (u.map e.toEquiv.toEmbedding) := by
    intro u
    cases t <;> simp only [IsSubposet3Type, subsetEdgeCount_map e u]
    · constructor
      · rintro ⟨hc, a, ha, b, hb, c, hc', hne, hab, hac⟩
        refine ⟨hc, e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
          e c, Finset.mem_map.mpr ⟨c, hc', rfl⟩, e.injective.ne hne,
          e.map_rel_iff.mpr hab, e.map_rel_iff.mpr hac⟩
      · rintro ⟨hc, a, ha, b, hb, c, hc', hne, hab, hac⟩
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        rcases Finset.mem_map.mp hc' with ⟨c', hc'', rfl⟩
        exact ⟨hc, a', ha', b', hb', c', hc'', fun h => hne (congrArg e h),
          e.map_rel_iff.mp hab, e.map_rel_iff.mp hac⟩
    · constructor
      · rintro ⟨hc, a, ha, b, hb, c, hc', hne, hac, hbc⟩
        refine ⟨hc, e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
          e c, Finset.mem_map.mpr ⟨c, hc', rfl⟩, e.injective.ne hne,
          e.map_rel_iff.mpr hac, e.map_rel_iff.mpr hbc⟩
      · rintro ⟨hc, a, ha, b, hb, c, hc', hne, hac, hbc⟩
        rcases Finset.mem_map.mp ha with ⟨a', ha', rfl⟩
        rcases Finset.mem_map.mp hb with ⟨b', hb', rfl⟩
        rcases Finset.mem_map.mp hc' with ⟨c', hc'', rfl⟩
        exact ⟨hc, a', ha', b', hb', c', hc'', fun h => hne (congrArg e h),
          e.map_rel_iff.mp hac, e.map_rel_iff.mp hbc⟩
  unfold subposet3Count
  refine Finset.card_bij (fun u _ => u.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hu ⊢
    exact ⟨by simpa using hu.1, (htype u).mp hu.2⟩
  · intro u1 _ u2 _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro v hv
    refine ⟨v.map e.symm.toEquiv.toEmbedding, ?_, finset_map_relIso_symm e v⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and] at hv ⊢
    exact ⟨by simpa using hv.1, (htype _).mpr (by simpa [finset_map_relIso_symm e v] using hv.2)⟩

theorem subposet3Count_flip {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] (t : Subposet3) :
    subposet3Count (flipRel r) t = subposet3Count r t.dual := by
  unfold subposet3Count
  congr 1
  ext u
  simp only [Finset.mem_filter]
  refine and_congr Iff.rfl ?_
  cases t <;> simp only [IsSubposet3Type, Subposet3.dual, subsetEdgeCount_flip, flipRel]
  · constructor
    · rintro ⟨hc, a, ha, b, hb, c, hc', hne, hba, hca⟩
      exact ⟨hc, b, hb, c, hc', a, ha, hne, hba, hca⟩
    · rintro ⟨hc, b, hb, c, hc', a, ha, hne, hba, hca⟩
      exact ⟨hc, a, ha, b, hb, c, hc', hne, hba, hca⟩
  · constructor
    · rintro ⟨hc, a, ha, b, hb, c, hc', hne, hca, hcb⟩
      exact ⟨hc, c, hc', a, ha, b, hb, hne, hca, hcb⟩
    · rintro ⟨hc, c, hc', a, ha, b, hb, hne, hca, hcb⟩
      exact ⟨hc, a, ha, b, hb, c, hc', hne, hca, hcb⟩

/-- Semantic equivalence: on any `CausalSet`, `IsSubposet3Type` matches exact
induced order-isomorphism to the five canonical three-element posets. -/
theorem isSubposet3Type_iff_relIso {α : Type*} [DecidableEq α] (C : CausalSet α)
    [DecidableRel C.before] (t : Subposet3) (s : Finset α) (hs : s.card = 3) :
    IsSubposet3Type C.before t s ↔
      Nonempty ((fun a b : s => C.before a.1 b.1) ≃r Subposet3.rel t) := by
  obtain ⟨x, y, z, hxy, hxz, hyz, rfl⟩ := Finset.card_eq_three.mp hs
  let rxy := decide (C.before x y)
  let ryx := decide (C.before y x)
  let rxz := decide (C.before x z)
  let rzx := decide (C.before z x)
  let ryz := decide (C.before y z)
  let rzy := decide (C.before z y)
  let toSub : Fin 3 → ({x, y, z} : Finset α)
    | ⟨0, _⟩ => ⟨x, by simp⟩
    | ⟨1, _⟩ => ⟨y, by simp⟩
    | ⟨2, _⟩ => ⟨z, by simp⟩
  let fromSub : ({x, y, z} : Finset α) → Fin 3 := fun u =>
    if u.1 = x then 0 else if u.1 = y then 1 else 2
  have hleft : Function.LeftInverse fromSub toSub := by
    intro i
    fin_cases i <;> simp [toSub, fromSub, hxy.symm, hxz.symm, hyz.symm]
  have hright : Function.RightInverse fromSub toSub := by
    intro ⟨u, hu⟩
    simp only [Finset.mem_insert, Finset.mem_singleton] at hu
    rcases hu with rfl | rfl | rfl <;> simp [toSub, fromSub, hxy.symm, hxz.symm, hyz.symm]
  let ef : Fin 3 ≃ ({x, y, z} : Finset α) := ⟨toSub, fromSub, hleft, hright⟩
  let q : Fin 3 → Fin 3 → Bool := fun i j =>
    match i.val, j.val with
    | 0, 1 => rxy | 1, 0 => ryx
    | 0, 2 => rxz | 2, 0 => rzx
    | 1, 2 => ryz | 2, 1 => rzy
    | _, _ => false
  have hq : ∀ i j : Fin 3, C.before (ef i).1 (ef j).1 ↔ q i j = true := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      simp [ef, toSub, q, rxy, ryx, rxz, rzx, ryz, rzy, C.irrefl]
  let eIso : (fun i j : Fin 3 => q i j = true) ≃r
      (fun a b : ({x, y, z} : Finset α) => C.before a.1 b.1) :=
    { toEquiv := ef
      map_rel_iff' := @fun i j => hq i j }
  have htrans : ∀ i j k : Fin 3, q i j = true → q j k = true → q i k = true := by
    intro i j k hij hjk
    exact (hq i k).mp (C.trans ((hq i j).mpr hij) ((hq j k).mpr hjk))
  have hasymm : ∀ i j : Fin 3, q i j = true → q j i = true → False := by
    intro i j hij hji
    exact C.asymm ((hq i j).mpr hij) ((hq j i).mpr hji)
  have hedges_fin : subsetEdgeCount C.before {x, y, z} =
      (Finset.univ.filter fun p : Fin 3 × Fin 3 => q p.1 p.2 = true).card := by
    unfold subsetEdgeCount
    refine Finset.card_bij (fun p hp =>
      (ef.symm ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩,
       ef.symm ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)) ?_ ?_ ?_
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      have hrel := (Finset.mem_filter.mp hp).2
      have hsub := hq (ef.symm ⟨p.1, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).1⟩)
        (ef.symm ⟨p.2, (Finset.mem_product.mp (Finset.mem_filter.mp hp).1).2⟩)
      exact hsub.mp (by simpa using hrel)
    · intro p1 hp1 p2 hp2 h
      have h1 := Prod.mk.inj h
      have e1 := congrArg (fun k => (ef k).1) h1.1
      have e2 := congrArg (fun k => (ef k).1) h1.2
      simp only [Equiv.apply_symm_apply] at e1 e2
      exact Prod.ext e1 e2
    · intro p hp
      refine ⟨((ef p.1).1, (ef p.2).1), ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_product]
        exact ⟨⟨(ef p.1).2, (ef p.2).2⟩, (hq p.1 p.2).mpr (Finset.mem_filter.mp hp).2⟩
      · exact Prod.ext (ef.symm_apply_apply p.1) (ef.symm_apply_apply p.2)
  have hedges : subsetEdgeCount C.before {x, y, z} =
      (if rxy then 1 else 0) + (if ryx then 1 else 0) + (if rxz then 1 else 0) +
      (if rzx then 1 else 0) + (if ryz then 1 else 0) + (if rzy then 1 else 0) := by
    rw [hedges_fin, Finset.card_filter, Fintype.sum_prod_type]
    simp only [Fin.sum_univ_three, q, Fin.val_zero, Fin.val_one, Fin.val_two,
      Bool.false_eq_true, ↓reduceIte, add_zero, zero_add]
    omega
  have hvee : (∃ a ∈ ({x, y, z} : Finset α), ∃ b ∈ ({x, y, z} : Finset α),
      ∃ c ∈ ({x, y, z} : Finset α), b ≠ c ∧ C.before a b ∧ C.before a c) ↔
      ((rxy && rxz) || (ryx && ryz) || (rzx && rzy)) = true := by
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, hne, hab, hac⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      all_goals try exact absurd hab (C.irrefl _)
      all_goals try exact absurd hac (C.irrefl _)
      all_goals simp [rxy, ryx, rxz, rzx, ryz, rzy, hab, hac]
    · intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true, rxy, ryx, rxz, rzx, ryz, rzy,
        decide_eq_true_eq] at h
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact ⟨x, by simp, y, by simp, z, by simp, hyz, h1, h2⟩
      · exact ⟨y, by simp, x, by simp, z, by simp, hxz, h1, h2⟩
      · exact ⟨z, by simp, x, by simp, y, by simp, hxy, h1, h2⟩
  have hwedge : (∃ a ∈ ({x, y, z} : Finset α), ∃ b ∈ ({x, y, z} : Finset α),
      ∃ c ∈ ({x, y, z} : Finset α), a ≠ b ∧ C.before a c ∧ C.before b c) ↔
      ((ryx && rzx) || (rxy && rzy) || (rxz && ryz)) = true := by
    constructor
    · rintro ⟨a, ha, b, hb, c, hc, hne, hac, hbc⟩
      simp only [Finset.mem_insert, Finset.mem_singleton] at ha hb hc
      rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl <;>
        rcases hc with rfl | rfl | rfl
      all_goals try exact absurd rfl hne
      all_goals try exact absurd hac (C.irrefl _)
      all_goals try exact absurd hbc (C.irrefl _)
      all_goals simp [rxy, ryx, rxz, rzx, ryz, rzy, hac, hbc]
    · intro h
      simp only [Bool.or_eq_true, Bool.and_eq_true, rxy, ryx, rxz, rzx, ryz, rzy,
        decide_eq_true_eq] at h
      rcases h with (⟨h1, h2⟩ | ⟨h1, h2⟩) | ⟨h1, h2⟩
      · exact ⟨y, by simp, z, by simp, x, by simp, hyz, h1, h2⟩
      · exact ⟨x, by simp, z, by simp, y, by simp, hxz, h1, h2⟩
      · exact ⟨x, by simp, y, by simp, z, by simp, hxy, h1, h2⟩
  have hiso_iff : Nonempty ((fun a b : ({x, y, z} : Finset α) => C.before a.1 b.1) ≃r Subposet3.rel t) ↔
      ∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3, q i j = true ↔ Subposet3.rel t (σ i) (σ j) := by
    constructor
    · rintro ⟨e⟩
      let e' := eIso.trans e
      exact ⟨e'.toEquiv, fun i j => e'.map_rel_iff.symm⟩
    · rintro ⟨σ, hσ⟩
      exact ⟨eIso.symm.trans ⟨σ, @fun i j => (hσ i j).symm⟩⟩
  rw [hiso_iff]
  have hfin : ∀ (b01 b10 b02 b20 b12 b21 : Bool) (t0 : Subposet3),
      let r3 : Fin 3 → Fin 3 → Bool := fun i j =>
        match i.val, j.val with
        | 0, 1 => b01 | 1, 0 => b10
        | 0, 2 => b02 | 2, 0 => b20
        | 1, 2 => b12 | 2, 1 => b21
        | _, _ => false
      let ec : ℕ :=
        (if b01 then 1 else 0) + (if b10 then 1 else 0) + (if b02 then 1 else 0) +
        (if b20 then 1 else 0) + (if b12 then 1 else 0) + (if b21 then 1 else 0)
      (∀ i j k : Fin 3, r3 i j = true → r3 j k = true → r3 i k = true) →
      (∀ i j : Fin 3, r3 i j = true → r3 j i = true → False) →
      ((match t0 with
        | .antichain3 => ec = 0
        | .chain2Plus1 => ec = 1
        | .vee => ec = 2 ∧ ((b01 && b02) || (b10 && b12) || (b20 && b21)) = true
        | .wedge => ec = 2 ∧ ((b10 && b20) || (b01 && b21) || (b02 && b12)) = true
        | .chain3 => ec = 3) ↔
        ∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3, r3 i j = true ↔ Subposet3.rel t0 (σ i) (σ j)) := by
    intro b01 b10 b02 b20 b12 b21 t0
    let permList : List (Fin 3 → Fin 3) :=
      [ fun i => i,
        fun i => match i.val with | 0 => 0 | 1 => 2 | _ => 1,
        fun i => match i.val with | 0 => 1 | 1 => 0 | _ => 2,
        fun i => match i.val with | 0 => 1 | 1 => 2 | _ => 0,
        fun i => match i.val with | 0 => 2 | 1 => 0 | _ => 1,
        fun i => match i.val with | 0 => 2 | 1 => 1 | _ => 0 ]
    have hperm_iff : ∀ (r3 : Fin 3 → Fin 3 → Bool),
        (∃ σ : Equiv.Perm (Fin 3), ∀ i j : Fin 3, r3 i j = true ↔ Subposet3.rel t0 (σ i) (σ j)) ↔
        (∃ g ∈ permList, ∀ i j : Fin 3, r3 i j = true ↔ Subposet3.rel t0 (g i) (g j)) := by
      intro r3
      constructor
      · rintro ⟨σ, hσ⟩
        have h01 : σ 0 ≠ σ 1 := σ.injective.ne (by decide)
        have h02 : σ 0 ≠ σ 2 := σ.injective.ne (by decide)
        have h12 : σ 1 ≠ σ 2 := σ.injective.ne (by decide)
        have hmem : (fun i => σ i) ∈ permList := by
          have hall : ∀ (a b c : Fin 3), a ≠ b → a ≠ c → b ≠ c →
              (fun i : Fin 3 => match i.val with | 0 => a | 1 => b | _ => c) ∈ permList := by
            intro a b c hab hac hbc
            fin_cases a <;> fin_cases b <;> fin_cases c <;> try contradiction
            all_goals simp only [permList, List.mem_cons, List.not_mem_nil, or_false]
            · left; funext i; fin_cases i <;> rfl
            · right; left; funext i; fin_cases i <;> rfl
            · right; right; left; funext i; fin_cases i <;> rfl
            · right; right; right; left; funext i; fin_cases i <;> rfl
            · right; right; right; right; left; funext i; fin_cases i <;> rfl
            · right; right; right; right; right; funext i; fin_cases i <;> rfl
          have heq : (fun i => σ i) =
              (fun i : Fin 3 => match i.val with | 0 => σ 0 | 1 => σ 1 | _ => σ 2) := by
            funext i; fin_cases i <;> rfl
          rw [heq]
          exact hall (σ 0) (σ 1) (σ 2) h01 h02 h12
        exact ⟨fun i => σ i, hmem, hσ⟩
      · rintro ⟨g, hg, hσ⟩
        have hinj : Function.Injective g := by
          simp only [permList, List.mem_cons, List.not_mem_nil, or_false] at hg
          rcases hg with rfl | rfl | rfl | rfl | rfl | rfl
          · exact by decide
          · exact by decide
          · exact by decide
          · exact by decide
          · exact by decide
          · exact by decide
        exact ⟨Equiv.ofBijective g ⟨hinj, Finite.surjective_of_injective hinj⟩, hσ⟩
    dsimp only
    rw [hperm_iff]
    cases t0 <;> (unfold Subposet3.rel; revert b01 b10 b02 b20 b12 b21; decide)
  have hres := hfin rxy ryx rxz rzx ryz rzy t htrans hasymm
  cases t <;> simp only [IsSubposet3Type, hedges, hvee, hwedge] at hres ⊢ <;> exact hres

theorem hasSquare_iff_pos_squareCount {α : Type*} [Fintype α] [DecidableEq α]
    (C : CausalSet α) [DecidableRel C.before] :
    HasSquare C.before ↔ 0 < squareCount C.before := by
  unfold squareCount HasSquare
  rw [Finset.card_pos]
  constructor
  · rintro ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩
    have hac_ne : a ≠ c := fun h => C.irrefl c (h ▸ hac)
    have had_ne : a ≠ d := fun h => C.irrefl d (h ▸ had)
    have hbc_ne : b ≠ c := fun h => C.irrefl c (h ▸ hbc)
    have hbd_ne : b ≠ d := fun h => C.irrefl d (h ▸ hbd)
    refine ⟨{a, b, c, d}, ?_⟩
    have hcard : ({a, b, c, d} : Finset α).card = 4 := by
      rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem,
          Finset.card_insert_of_notMem, Finset.card_singleton]
      · simp [hcd.1]
      · simp [hbc_ne, hbd_ne]
      · simp [hab.1, hac_ne, had_ne]
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and]
    exact ⟨hcard, hcard, a, by simp, b, by simp, c, by simp, d, by simp,
      hab, hcd, hac, had, hbc, hbd⟩
  · rintro ⟨s, hs⟩
    simp only [Finset.mem_filter, IsSquareSubset] at hs
    rcases hs.2.2 with ⟨a, _, b, _, c, _, d, _, hab, hcd, hac, had, hbc, hbd⟩
    exact ⟨a, b, c, d, hab, hcd, hac, had, hbc, hbd⟩

theorem squareCount_congr {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (e : r ≃r s) : squareCount r = squareCount s := by
  have inc {a b} (k : Incomparable r a b) : Incomparable s (e a) (e b) :=
    ⟨e.injective.ne k.1, fun t => k.2.1 (e.map_rel_iff.mp t), fun t => k.2.2 (e.map_rel_iff.mp t)⟩
  have inc_inv {a b} (k : Incomparable s (e a) (e b)) : Incomparable r a b :=
    ⟨fun h => k.1 (congrArg e h), fun t => k.2.1 (e.map_rel_iff.mpr t),
      fun t => k.2.2 (e.map_rel_iff.mpr t)⟩
  unfold squareCount
  refine Finset.card_bij (fun u _ => u.map e.toEquiv.toEmbedding) ?_ ?_ ?_
  · intro u hu
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      IsSquareSubset] at hu ⊢
    rcases hu.2.2 with ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd⟩
    exact ⟨by simpa using hu.1, by simpa using hu.1,
      e a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
      e c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, e d, Finset.mem_map.mpr ⟨d, hd, rfl⟩,
      inc hab, inc hcd, e.map_rel_iff.mpr hac, e.map_rel_iff.mpr had,
      e.map_rel_iff.mpr hbc, e.map_rel_iff.mpr hbd⟩
  · intro u1 _ u2 _ h
    exact Finset.map_injective e.toEquiv.toEmbedding h
  · intro v hv
    refine ⟨v.map e.symm.toEquiv.toEmbedding, ?_, finset_map_relIso_symm e v⟩
    simp only [Finset.mem_filter, Finset.mem_powersetCard, Finset.subset_univ, true_and,
      IsSquareSubset] at hv ⊢
    rcases hv.2.2 with ⟨a, ha, b, hb, c, hc, d, hd, hab, hcd, hac, had, hbc, hbd⟩
    refine ⟨by simpa using hv.1, by simpa using hv.1,
      e.symm a, Finset.mem_map.mpr ⟨a, ha, rfl⟩, e.symm b, Finset.mem_map.mpr ⟨b, hb, rfl⟩,
      e.symm c, Finset.mem_map.mpr ⟨c, hc, rfl⟩, e.symm d, Finset.mem_map.mpr ⟨d, hd, rfl⟩,
      ?_, ?_, ?_, ?_, ?_, ?_⟩
    · exact inc_inv (by simpa using hab)
    · exact inc_inv (by simpa using hcd)
    · exact e.map_rel_iff.mp (by simpa using hac)
    · exact e.map_rel_iff.mp (by simpa using had)
    · exact e.map_rel_iff.mp (by simpa using hbc)
    · exact e.map_rel_iff.mp (by simpa using hbd)

/-! ## Section 3: Explicit graded bounded counterexamples `P7a`, `P7b` and `P8a`, `P8b` -/

/-- Bounded relation obtained by adjoining bottom `0` and top `m + 1` to an
interior relation on `Fin m`. -/
def addBoundsRel {m : ℕ} (R : Fin m → Fin m → Prop) (a b : Fin (m + 2)) : Prop :=
  (a.val = 0 ∧ 0 < b.val) ∨
  (a.val < m + 1 ∧ b.val = m + 1) ∨
  ∃ (ha : 1 ≤ a.val ∧ a.val ≤ m) (hb : 1 ≤ b.val ∧ b.val ≤ m),
    R ⟨a.val - 1, by omega⟩ ⟨b.val - 1, by omega⟩

instance addBoundsRel_decidable {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    DecidableRel (addBoundsRel R) := by
  intro a b
  unfold addBoundsRel
  infer_instance

/-- Exact `Fin 7` graded bounded pair `(P7a, P7b)` with height `4`. -/
def p7aEdge (a b : Fin 7) : Bool :=
  (a.val == 0 && 0 < b.val) ||
  (a.val < 6 && b.val == 6) ||
  (a.val == 1 && (b.val == 2 || b.val == 3 || b.val == 4 || b.val == 5)) ||
  (a.val == 2 && (b.val == 3 || b.val == 4 || b.val == 5))

def p7bEdge (a b : Fin 7) : Bool :=
  (a.val == 0 && 0 < b.val) ||
  (a.val < 6 && b.val == 6) ||
  (a.val == 1 && (b.val == 2 || b.val == 3 || b.val == 4 || b.val == 5)) ||
  (a.val == 2 && b.val == 4) ||
  (a.val == 3 && (b.val == 4 || b.val == 5))

def P7a : BoundedCausalSet (Fin 7) where
  before a b := p7aEdge a b = true
  irrefl := by decide
  trans := by decide
  finiteDiamond := fun _ _ => Set.toFinite _
  bot := 0
  top := 6
  bot_before := by decide
  before_top := by decide

def P7b : BoundedCausalSet (Fin 7) where
  before a b := p7bEdge a b = true
  irrefl := by decide
  trans := by decide
  finiteDiamond := fun _ _ => Set.toFinite _
  bot := 0
  top := 6
  bot_before := by decide
  before_top := by decide

instance : DecidableRel P7a.before := fun a b => inferInstanceAs (Decidable (p7aEdge a b = true))
instance : DecidableRel P7b.before := fun a b => inferInstanceAs (Decidable (p7bEdge a b = true))

/-- Shared chain histogram of `P7a` and `P7b`: `(1, 7, 18, 22, 13, 3, 0, ...)`. -/
def p7ChainProfile : ℕ → ℕ
  | 0 => 1
  | 1 => 7
  | 2 => 18
  | 3 => 22
  | 4 => 13
  | 5 => 3
  | _ => 0

/-- Shared interval abundance of `P7a` and `P7b`: `(8, 4, 3, 1, 1, 1, 0, ...)`. -/
def p7IntervalProfile : ℕ → ℕ
  | 0 => 8
  | 1 => 4
  | 2 => 3
  | 3 => 1
  | 4 => 1
  | 5 => 1
  | _ => 0

private theorem p7a_chainWords_six : chainWords P7a.before 6 = ∅ := by decide
private theorem p7b_chainWords_six : chainWords P7b.before 6 = ∅ := by decide

theorem P7a_chainHistogram (k : ℕ) : chainHistogram P7a.before k = p7ChainProfile k := by
  by_cases h : k < 6
  · have hsmall : ∀ i : Fin 6, chainHistogram P7a.before i.val = p7ChainProfile i.val := by decide
    exact hsmall ⟨k, h⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [chainHistogram, chainWords_empty_above _ p7a_chainWords_six d, Finset.card_empty,
      Nat.add_comm]
    rfl

theorem P7b_chainHistogram (k : ℕ) : chainHistogram P7b.before k = p7ChainProfile k := by
  by_cases h : k < 6
  · have hsmall : ∀ i : Fin 6, chainHistogram P7b.before i.val = p7ChainProfile i.val := by decide
    exact hsmall ⟨k, h⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [chainHistogram, chainWords_empty_above _ p7b_chainWords_six d, Finset.card_empty,
      Nat.add_comm]
    rfl

theorem P7a_intervalAbundance (k : ℕ) : intervalAbundance P7a.before k = p7IntervalProfile k := by
  by_cases h : k < 8
  · have hsmall : ∀ i : Fin 8, intervalAbundance P7a.before i.val = p7IntervalProfile i.val := by
      decide
    exact hsmall ⟨k, h⟩
  · rw [intervalAbundance_above _ (by simpa using Nat.lt_of_succ_le (Nat.le_of_not_gt h))]
    have : 6 ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [Nat.add_comm]
    rfl

theorem P7b_intervalAbundance (k : ℕ) : intervalAbundance P7b.before k = p7IntervalProfile k := by
  by_cases h : k < 8
  · have hsmall : ∀ i : Fin 8, intervalAbundance P7b.before i.val = p7IntervalProfile i.val := by
      decide
    exact hsmall ⟨k, h⟩
  · rw [intervalAbundance_above _ (by simpa using Nat.lt_of_succ_le (Nat.le_of_not_gt h))]
    have : 6 ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [Nat.add_comm]
    rfl

theorem P7a_isGraded : IsGraded P7a 4 := by
  refine ⟨fun x => match x.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 | 4 | 5 => 3 | _ => 4,
    rfl, rfl, ?_⟩
  intro a b hab
  have hlink : P7a.before a b ∧ intervalPoints P7a.before a b = ∅ := by
    refine ⟨hab.1, Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
    have hz' : z ∈ openDiamond P7a.before a b := (mem_intervalPoints _).mp hz
    rw [hab.2] at hz'
    exact hz'
  have hcheck : ∀ u v : Fin 7, P7a.before u v ∧ intervalPoints P7a.before u v = ∅ →
      (match v.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 | 4 | 5 => 3 | _ => 4) =
      (match u.val with | 0 => 0 | 1 => 1 | 2 => 2 | 3 | 4 | 5 => 3 | _ => 4) + 1 := by decide
  exact hcheck a b hlink

theorem P7b_isGraded : IsGraded P7b 4 := by
  refine ⟨fun x => match x.val with | 0 => 0 | 1 => 1 | 2 | 3 => 2 | 4 | 5 => 3 | _ => 4,
    rfl, rfl, ?_⟩
  intro a b hab
  have hlink : P7b.before a b ∧ intervalPoints P7b.before a b = ∅ := by
    refine ⟨hab.1, Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
    have hz' : z ∈ openDiamond P7b.before a b := (mem_intervalPoints _).mp hz
    rw [hab.2] at hz'
    exact hz'
  have hcheck : ∀ u v : Fin 7, P7b.before u v ∧ intervalPoints P7b.before u v = ∅ →
      (match v.val with | 0 => 0 | 1 => 1 | 2 | 3 => 2 | 4 | 5 => 3 | _ => 4) =
      (match u.val with | 0 => 0 | 1 => 1 | 2 | 3 => 2 | 4 | 5 => 3 | _ => 4) + 1 := by decide
  exact hcheck a b hlink

theorem P7_separated_by_antichains :
    antichainHistogram P7a.before 3 = 1 ∧ antichainHistogram P7b.before 3 = 0 := by
  decide

theorem P7_separated_by_degreeProfile :
    degreeProfile P7a.before ≠ degreeProfile P7b.before ∧
    degreeProfile P7a.before ≠ dualDegreeProfile (degreeProfile P7b.before) := by
  have h1 : (4, 2) ∈ degreeProfile P7a.before := by decide
  have h2 : (4, 2) ∉ degreeProfile P7b.before := by decide
  have h3 : (4, 2) ∉ dualDegreeProfile (degreeProfile P7b.before) := by decide
  exact ⟨fun heq => h2 (heq ▸ h1), fun heq => h3 (heq ▸ h1)⟩

theorem P7_separated_by_subposet3 :
    subposet3Count P7a.before .antichain3 = 1 ∧
    subposet3Count P7b.before .antichain3 = 0 ∧
    subposet3Count P7a.before .chain2Plus1 = 0 ∧
    subposet3Count P7b.before .chain2Plus1 = 2 := by
  decide

theorem P7_not_isoOrDual : ¬ IsoOrDual P7a.before P7b.before := by
  have h1 := P7_separated_by_antichains.1
  have h2 := P7_separated_by_antichains.2
  rintro (h | h)
  · obtain ⟨e⟩ := h
    have ha := antichainHistogram_congr e 3
    omega
  · obtain ⟨e⟩ := h
    have ha := (antichainHistogram_congr e 3).trans (antichainHistogram_flip P7b.before 3)
    omega

/-- Exact `Fin 8` graded bounded pair `(P8a, P8b)` with height `3`.
Interior on `{1, ..., 6}`:
`P8a` is the 6-vertex fence `1 < 3 > 2 < 5 > 4 < 6` (zero four-event squares).
`P8b` is the disjoint union of the square `{1, 2} < {3, 4}` and the link `5 < 6`. -/
def p8aEdge (a b : Fin 8) : Bool :=
  (a.val == 0 && 0 < b.val) ||
  (a.val < 7 && b.val == 7) ||
  (a.val == 1 && b.val == 3) ||
  (a.val == 2 && (b.val == 3 || b.val == 5)) ||
  (a.val == 4 && (b.val == 5 || b.val == 6))

def p8bEdge (a b : Fin 8) : Bool :=
  (a.val == 0 && 0 < b.val) ||
  (a.val < 7 && b.val == 7) ||
  ((a.val == 1 || a.val == 2) && (b.val == 3 || b.val == 4)) ||
  (a.val == 5 && b.val == 6)

def P8a : BoundedCausalSet (Fin 8) where
  before a b := p8aEdge a b = true
  irrefl := by decide
  trans := by decide
  finiteDiamond := fun _ _ => Set.toFinite _
  bot := 0
  top := 7
  bot_before := by decide
  before_top := by decide

def P8b : BoundedCausalSet (Fin 8) where
  before a b := p8bEdge a b = true
  irrefl := by decide
  trans := by decide
  finiteDiamond := fun _ _ => Set.toFinite _
  bot := 0
  top := 7
  bot_before := by decide
  before_top := by decide

instance : DecidableRel P8a.before := fun a b => inferInstanceAs (Decidable (p8aEdge a b = true))
instance : DecidableRel P8b.before := fun a b => inferInstanceAs (Decidable (p8bEdge a b = true))

/-- Shared chain histogram of `P8a` and `P8b`: `(1, 8, 18, 16, 5, 0, ...)`. -/
def p8ChainProfile : ℕ → ℕ
  | 0 => 1
  | 1 => 8
  | 2 => 18
  | 3 => 16
  | 4 => 5
  | _ => 0

/-- Shared interval abundance of `P8a` and `P8b`: `(11, 2, 4, 0, 0, 0, 1, 0, ...)`. -/
def p8IntervalProfile : ℕ → ℕ
  | 0 => 11
  | 1 => 2
  | 2 => 4
  | 6 => 1
  | _ => 0

/-- Shared antichain histogram of `P8a` and `P8b`: `(1, 8, 10, 4, 0, ...)`. -/
def p8AntichainProfile : ℕ → ℕ
  | 0 => 1
  | 1 => 8
  | 2 => 10
  | 3 => 4
  | _ => 0

/-- Shared three-event induced subposet spectrum of `P8a` and `P8b`. -/
def p8Subposet3Profile : Subposet3 → ℕ
  | .antichain3 => 4
  | .chain2Plus1 => 12
  | .vee => 12
  | .wedge => 12
  | .chain3 => 16

private theorem p8a_chainWords_five : chainWords P8a.before 5 = ∅ := by decide
private theorem p8b_chainWords_five : chainWords P8b.before 5 = ∅ := by decide

theorem P8a_chainHistogram (k : ℕ) : chainHistogram P8a.before k = p8ChainProfile k := by
  by_cases h : k < 5
  · have hsmall : ∀ i : Fin 5, chainHistogram P8a.before i.val = p8ChainProfile i.val := by decide
    exact hsmall ⟨k, h⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [chainHistogram, chainWords_empty_above _ p8a_chainWords_five d, Finset.card_empty,
      Nat.add_comm]
    rfl

theorem P8b_chainHistogram (k : ℕ) : chainHistogram P8b.before k = p8ChainProfile k := by
  by_cases h : k < 5
  · have hsmall : ∀ i : Fin 5, chainHistogram P8b.before i.val = p8ChainProfile i.val := by decide
    exact hsmall ⟨k, h⟩
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [chainHistogram, chainWords_empty_above _ p8b_chainWords_five d, Finset.card_empty,
      Nat.add_comm]
    rfl

theorem P8a_intervalAbundance (k : ℕ) : intervalAbundance P8a.before k = p8IntervalProfile k := by
  by_cases h : k < 9
  · have hsmall : ∀ i : Fin 9, intervalAbundance P8a.before i.val = p8IntervalProfile i.val := by
      decide
    exact hsmall ⟨k, h⟩
  · rw [intervalAbundance_above _ (by simpa using Nat.lt_of_succ_le (Nat.le_of_not_gt h))]
    have : 7 ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [Nat.add_comm]
    rfl

theorem P8b_intervalAbundance (k : ℕ) : intervalAbundance P8b.before k = p8IntervalProfile k := by
  by_cases h : k < 9
  · have hsmall : ∀ i : Fin 9, intervalAbundance P8b.before i.val = p8IntervalProfile i.val := by
      decide
    exact hsmall ⟨k, h⟩
  · rw [intervalAbundance_above _ (by simpa using Nat.lt_of_succ_le (Nat.le_of_not_gt h))]
    have : 7 ≤ k := by omega
    obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le this
    rw [Nat.add_comm]
    rfl

private theorem antichain_zero_of_no_four {n : ℕ} (r : Fin n → Fin n → Prop) [DecidableRel r]
    (h4 : ∀ a b c d : Fin n, a < b → b < c → c < d →
      r a b ∨ r b a ∨ r a c ∨ r c a ∨ r a d ∨ r d a ∨
      r b c ∨ r c b ∨ r b d ∨ r d b ∨ r c d ∨ r d c)
    {k : ℕ} (hk : 4 ≤ k) : antichainHistogram r k = 0 := by
  unfold antichainHistogram
  apply Finset.card_eq_zero.mpr
  apply Finset.filter_eq_empty_iff.mpr
  intro s hs hanti
  have hcard : s.card = k := (Finset.mem_powersetCard.mp hs).2
  have hle : 4 ≤ s.card := by omega
  obtain ⟨u, hus, huc⟩ := Finset.exists_subset_card_eq hle
  let l := u.sort (· ≤ ·)
  have hlen : l.length = 4 := by simp [l, huc]
  have hnd : l.Nodup := u.sort_nodup (· ≤ ·)
  have hsorted : l.Pairwise (· ≤ ·) := u.pairwise_sort (· ≤ ·)
  match hl : l, hlen with
  | [a, b, c, d], _ =>
    have hmem : ∀ x, x ∈ ([a, b, c, d] : List (Fin n)) → x ∈ s := fun x hx =>
      hus ((Finset.mem_sort (· ≤ ·)).mp (by rw [show u.sort (· ≤ ·) = [a, b, c, d] from hl]; exact hx))
    have ha : a ∈ s := hmem a (by simp)
    have hb : b ∈ s := hmem b (by simp)
    have hc : c ∈ s := hmem c (by simp)
    have hd : d ∈ s := hmem d (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false,
      forall_eq_or_imp, forall_eq] at hsorted
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or] at hnd
    have hab : a < b := lt_of_le_of_ne hsorted.1.1 hnd.1.1
    have hbc : b < c := lt_of_le_of_ne hsorted.2.1.1 hnd.2.1.1
    have hcd : c < d := lt_of_le_of_ne hsorted.2.2.1 hnd.2.2.1
    rcases h4 a b c d hab hbc hcd with h | h | h | h | h | h | h | h | h | h | h | h
    · exact hanti a ha b hb h
    · exact hanti b hb a ha h
    · exact hanti a ha c hc h
    · exact hanti c hc a ha h
    · exact hanti a ha d hd h
    · exact hanti d hd a ha h
    · exact hanti b hb c hc h
    · exact hanti c hc b hb h
    · exact hanti b hb d hd h
    · exact hanti d hd b hb h
    · exact hanti c hc d hd h
    · exact hanti d hd c hc h

theorem P8a_antichainHistogram (k : ℕ) :
    antichainHistogram P8a.before k = p8AntichainProfile k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have h4 : ∀ a b c d : Fin 8, a < b → b < c → c < d →
        P8a.before a b ∨ P8a.before b a ∨ P8a.before a c ∨ P8a.before c a ∨
        P8a.before a d ∨ P8a.before d a ∨ P8a.before b c ∨ P8a.before c b ∨
        P8a.before b d ∨ P8a.before d b ∨ P8a.before c d ∨ P8a.before d c := by decide
    exact antichain_zero_of_no_four P8a.before h4 (by omega)

theorem P8b_antichainHistogram (k : ℕ) :
    antichainHistogram P8b.before k = p8AntichainProfile k := by
  match k with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | k + 4 =>
    have h4 : ∀ a b c d : Fin 8, a < b → b < c → c < d →
        P8b.before a b ∨ P8b.before b a ∨ P8b.before a c ∨ P8b.before c a ∨
        P8b.before a d ∨ P8b.before d a ∨ P8b.before b c ∨ P8b.before c b ∨
        P8b.before b d ∨ P8b.before d b ∨ P8b.before c d ∨ P8b.before d c := by decide
    exact antichain_zero_of_no_four P8b.before h4 (by omega)

theorem P8_degreeProfile_eq : degreeProfile P8a.before = degreeProfile P8b.before := by
  have h1 : degreeProfile P8a.before =
      {(0, 7), (1, 2), (1, 3), (1, 3), (2, 1), (3, 1), (3, 1), (7, 0)} := by decide
  have h2 : degreeProfile P8b.before =
      {(0, 7), (1, 2), (1, 3), (1, 3), (2, 1), (3, 1), (3, 1), (7, 0)} := by decide
  exact h1.trans h2.symm

theorem P8a_subposet3Count (t : Subposet3) :
    subposet3Count P8a.before t = p8Subposet3Profile t := by
  cases t <;> decide

theorem P8b_subposet3Count (t : Subposet3) :
    subposet3Count P8b.before t = p8Subposet3Profile t := by
  cases t <;> decide

theorem P8a_isGraded : IsGraded P8a 3 := by
  refine ⟨fun x => match x.val with | 0 => 0 | 1 | 2 | 4 => 1 | 3 | 5 | 6 => 2 | _ => 3,
    rfl, rfl, ?_⟩
  intro a b hab
  have hlink : P8a.before a b ∧ intervalPoints P8a.before a b = ∅ := by
    refine ⟨hab.1, Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
    have hz' : z ∈ openDiamond P8a.before a b := (mem_intervalPoints _).mp hz
    rw [hab.2] at hz'
    exact hz'
  have hcheck : ∀ u v : Fin 8, P8a.before u v ∧ intervalPoints P8a.before u v = ∅ →
      (match v.val with | 0 => 0 | 1 | 2 | 4 => 1 | 3 | 5 | 6 => 2 | _ => 3) =
      (match u.val with | 0 => 0 | 1 | 2 | 4 => 1 | 3 | 5 | 6 => 2 | _ => 3) + 1 := by decide
  exact hcheck a b hlink

theorem P8b_isGraded : IsGraded P8b 3 := by
  refine ⟨fun x => match x.val with | 0 => 0 | 1 | 2 | 5 => 1 | 3 | 4 | 6 => 2 | _ => 3,
    rfl, rfl, ?_⟩
  intro a b hab
  have hlink : P8b.before a b ∧ intervalPoints P8b.before a b = ∅ := by
    refine ⟨hab.1, Finset.eq_empty_iff_forall_notMem.mpr fun z hz => ?_⟩
    have hz' : z ∈ openDiamond P8b.before a b := (mem_intervalPoints _).mp hz
    rw [hab.2] at hz'
    exact hz'
  have hcheck : ∀ u v : Fin 8, P8b.before u v ∧ intervalPoints P8b.before u v = ∅ →
      (match v.val with | 0 => 0 | 1 | 2 | 5 => 1 | 3 | 4 | 6 => 2 | _ => 3) =
      (match u.val with | 0 => 0 | 1 | 2 | 5 => 1 | 3 | 4 | 6 => 2 | _ => 3) + 1 := by decide
  exact hcheck a b hlink

theorem P8a_no_square : ¬ HasSquare P8a.before := by
  unfold HasSquare Incomparable
  decide

theorem P8b_has_square : HasSquare P8b.before := by
  exact ⟨1, 2, 3, 4, by unfold Incomparable; decide, by unfold Incomparable; decide,
    by decide, by decide, by decide, by decide⟩

theorem P8_squareCount : squareCount P8a.before = 0 ∧ squareCount P8b.before = 1 := by
  decide

theorem P8_not_isoOrDual : ¬ IsoOrDual P8a.before P8b.before := by
  rintro (h | h)
  · obtain ⟨e⟩ := h
    exact P8a_no_square (map_hasSquare e.symm P8b_has_square)
  · obtain ⟨e⟩ := h
    exact P8a_no_square (map_hasSquare e.symm (hasSquare_dual P8b_has_square))

/-! ## Section 4: Topological sort and reduction to upper-triangular interiors -/

/-- Every nonempty finite strict partial order has a minimal element. -/
private theorem exists_minimal_of_causalSet {α : Type*} [Fintype α] [Nonempty α]
    (C : CausalSet α) : ∃ x₀ : α, ∀ y : α, ¬ C.before y x₀ := by
  classical
  suffices h : ∀ n (x : α), (Finset.univ.filter fun y => C.before y x).card = n →
      ∃ x₀ : α, ∀ y : α, ¬ C.before y x₀ by
    obtain ⟨x⟩ := ‹Nonempty α›
    exact h _ x rfl
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x hcard
    by_cases hmin : ∀ y : α, ¬ C.before y x
    · exact ⟨x, hmin⟩
    · push Not at hmin
      obtain ⟨y, hyx⟩ := hmin
      have hsub : (Finset.univ.filter fun z => C.before z y) ⊂
          (Finset.univ.filter fun z => C.before z x) := by
        rw [Finset.ssubset_iff_of_subset]
        · exact ⟨y, Finset.mem_filter.mpr ⟨Finset.mem_univ y, hyx⟩,
            fun h => C.irrefl y (Finset.mem_filter.mp h).2⟩
        · intro z hz
          exact Finset.mem_filter.mpr ⟨Finset.mem_univ z, C.trans (Finset.mem_filter.mp hz).2 hyx⟩
      have hlt : (Finset.univ.filter fun z => C.before z y).card < n :=
        hcard ▸ Finset.card_lt_card hsub
      exact ih _ hlt y rfl

/-- Linear extension (topological sort): every finite `CausalSet` of size `m`
is order-isomorphic to an upper-triangular strict partial order on `Fin m`. -/
theorem exists_upperTriangular_iso {m : ℕ} :
    ∀ {α : Type*} [Fintype α], Fintype.card α = m → ∀ (C : CausalSet α),
      ∃ R : Fin m → Fin m → Prop,
        (∀ i j, R i j → i < j) ∧
        (∀ i j k, R i j → R j k → R i k) ∧
        Nonempty (C.before ≃r R) := by
  induction m with
  | zero =>
    intro α _ hcard C
    have hempty : IsEmpty α := Fintype.card_eq_zero_iff.mp hcard
    refine ⟨fun _ _ => False, fun i => Fin.elim0 i, fun i => Fin.elim0 i, ?_⟩
    exact ⟨{ toEquiv := Equiv.equivOfIsEmpty α (Fin 0)
             map_rel_iff' := @fun a => hempty.elim a }⟩
  | succ m ih =>
    intro α _ hcard C
    classical
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨x₀, hx₀⟩ := exists_minimal_of_causalSet C
    let β := {y : α // y ≠ x₀}
    have hcardβ : Fintype.card β = m := by
      have h1 := Fintype.card_subtype_compl (fun y : α => y = x₀)
      have h2 : Fintype.card {y : α // y = x₀} = 1 := Fintype.card_unique
      have h3 : Fintype.card β = Fintype.card {y : α // ¬ y = x₀} := rfl
      omega
    let Cβ : CausalSet β :=
      { before := fun a b => C.before a.1 b.1
        irrefl := fun a => C.irrefl a.1
        trans := @fun a b c => C.trans
        finiteDiamond := fun _ _ => Set.toFinite _ }
    obtain ⟨Rβ, hupperβ, _, ⟨eβ⟩⟩ := ih hcardβ Cβ
    let toFin : α → Fin (m + 1) := fun a =>
      if h : a = x₀ then 0 else (eβ ⟨a, h⟩).succ
    let fromFin : Fin (m + 1) → α := fun i =>
      if h : i.val = 0 then x₀ else (eβ.symm ⟨i.val - 1, by omega⟩).1
    have hleft : Function.LeftInverse fromFin toFin := by
      intro a
      by_cases h : a = x₀
      · subst h; simp [toFin, fromFin]
      · simp [toFin, fromFin, h]
    have hright : Function.RightInverse fromFin toFin := by
      intro i
      by_cases h : i.val = 0
      · have hi : i = 0 := Fin.ext h
        subst hi
        simp [toFin, fromFin]
      · have hne' : (eβ.symm ⟨i.val - 1, by omega⟩).1 ≠ x₀ := (eβ.symm ⟨i.val - 1, by omega⟩).2
        simp only [fromFin, h, ↓reduceDIte, toFin, hne']
        ext
        simp only [Fin.val_succ, Subtype.coe_eta, RelIso.apply_symm_apply]
        omega
    let eqv : α ≃ Fin (m + 1) := ⟨toFin, fromFin, hleft, hright⟩
    let R : Fin (m + 1) → Fin (m + 1) → Prop := fun i j => C.before (eqv.symm i) (eqv.symm j)
    refine ⟨R, ?_, ?_, ⟨⟨eqv, @fun a b => by simp [R]⟩⟩⟩
    · intro i j hij
      have h1 : C.before (fromFin i) (fromFin j) := hij
      by_cases hj : j.val = 0
      · exfalso
        simp only [fromFin, hj, ↓reduceDIte] at h1
        exact hx₀ (fromFin i) h1
      · by_cases hi : i.val = 0
        · exact Fin.mk_lt_mk.mpr (by omega)
        · simp only [fromFin, hi, hj, ↓reduceDIte] at h1
          have hrel : Rβ ⟨i.val - 1, by omega⟩ ⟨j.val - 1, by omega⟩ := by
            have := eβ.symm.map_rel_iff (a := ⟨i.val - 1, by omega⟩) (b := ⟨j.val - 1, by omega⟩)
            exact this.mp h1
          have hlt := hupperβ _ _ hrel
          exact Fin.mk_lt_mk.mpr (by have := Fin.mk_lt_mk.mp hlt; omega)
    · intro i j k hij hjk
      exact C.trans hij hjk

/-- Every bounded causal set of size `m + 2` is order-isomorphic to
`addBoundsRel R` for an upper-triangular strict partial order `R` on `Fin m`. -/
theorem BoundedCausalSet.exists_iso_addBounds {m : ℕ} {α : Type*} [Fintype α]
    (hcard : Fintype.card α = m + 2) (C : BoundedCausalSet α) :
    ∃ R : Fin m → Fin m → Prop,
      (∀ i j, R i j → i < j) ∧
      (∀ i j k, R i j → R j k → R i k) ∧
      Nonempty (C.before ≃r addBoundsRel R) := by
  classical
  have hne_bot : ∃ x : α, x ≠ C.bot := by
    by_contra hall
    push Not at hall
    have hsub : Subsingleton α := ⟨fun a b => (hall a).trans (hall b).symm⟩
    have hle : Fintype.card α ≤ 1 := Fintype.card_le_one_iff_subsingleton.mpr hsub
    omega
  have hbt : C.bot ≠ C.top := C.bot_ne_top_of_nontrivial hne_bot
  let IntT := {x : α // x ≠ C.bot ∧ x ≠ C.top}
  have hcardInt : Fintype.card IntT = m := by
    have hfin : (Finset.univ.filter fun x : α => x ≠ C.bot ∧ x ≠ C.top) =
        (Finset.univ : Finset α) \ {C.bot, C.top} := by
      ext x
      simp
    rw [Fintype.card_subtype, hfin, Finset.card_sdiff]
    have hsub : ({C.bot, C.top} : Finset α) ⊆ Finset.univ := Finset.subset_univ _
    rw [Finset.inter_eq_left.mpr hsub, Finset.card_pair hbt, Finset.card_univ, hcard]
    omega
  let CInt : CausalSet IntT :=
    { before := fun a b => C.before a.1 b.1
      irrefl := fun a => C.irrefl a.1
      trans := @fun a b c => C.trans
      finiteDiamond := fun _ _ => Set.toFinite _ }
  obtain ⟨R, hupper, htrans, ⟨eInt⟩⟩ := exists_upperTriangular_iso hcardInt CInt
  let toF : α → Fin (m + 2) := fun x =>
    if hb : x = C.bot then 0
    else if ht : x = C.top then ⟨m + 1, by omega⟩
    else ⟨(eInt ⟨x, hb, ht⟩).val + 1, by omega⟩
  let fromF : Fin (m + 2) → α := fun i =>
    if h0 : i.val = 0 then C.bot
    else if hm : i.val = m + 1 then C.top
    else (eInt.symm ⟨i.val - 1, by omega⟩).1
  have hleft : Function.LeftInverse fromF toF := by
    intro x
    by_cases hb : x = C.bot
    · subst hb; simp [toF, fromF]
    · by_cases ht : x = C.top
      · subst ht; simp [toF, fromF, hb]
      · have h1 : (eInt ⟨x, hb, ht⟩).val + 1 ≠ 0 := by omega
        have h2 : (eInt ⟨x, hb, ht⟩).val + 1 ≠ m + 1 := by have := (eInt ⟨x, hb, ht⟩).isLt; omega
        simp only [toF, hb, ht, ↓reduceDIte, fromF, h1, h2]
        have hsub : (eInt ⟨x, hb, ht⟩).val + 1 - 1 = (eInt ⟨x, hb, ht⟩).val := by omega
        have hfin : (⟨(eInt ⟨x, hb, ht⟩).val + 1 - 1, by omega⟩ : Fin m) = eInt ⟨x, hb, ht⟩ :=
          Fin.ext hsub
        rw [hfin, RelIso.symm_apply_apply]
  have hright : Function.RightInverse fromF toF := by
    intro i
    by_cases h0 : i.val = 0
    · apply Fin.ext
      simp only [fromF, h0, ↓reduceDIte, toF, Fin.val_zero]
    · by_cases hm : i.val = m + 1
      · apply Fin.ext
        simp only [fromF, h0, ↓reduceDIte]
        simp only [hm, ↓reduceDIte, toF, hbt.symm]
      · have hp := (eInt.symm ⟨i.val - 1, by omega⟩).2
        simp only [fromF, h0, hm, ↓reduceDIte, toF, hp.1, hp.2]
        ext
        simp only [Subtype.coe_eta, RelIso.apply_symm_apply]
        omega
  let eqv : α ≃ Fin (m + 2) := ⟨toF, fromF, hleft, hright⟩
  refine ⟨R, hupper, htrans, ⟨⟨eqv, @fun x y => ?_⟩⟩⟩
  change addBoundsRel R (toF x) (toF y) ↔ C.before x y
  by_cases hxb : x = C.bot
  · subst hxb
    by_cases hyb : y = C.bot
    · subst hyb
      simp [toF, addBoundsRel, C.irrefl]
    · by_cases hyt : y = C.top
      · subst hyt
        simp [toF, addBoundsRel, hbt.symm, C.bot_before C.top hbt.symm]
      · simp [toF, addBoundsRel, hyb, hyt, C.bot_before y hyb]
  · by_cases hxt : x = C.top
    · subst hxt
      have hntop : ¬ C.before C.top y := by
        intro h
        by_cases hy : y = C.top
        · exact C.irrefl C.top (hy ▸ h)
        · exact C.asymm (C.before_top y hy) h
      by_cases hyb : y = C.bot
      · subst hyb; simp [toF, addBoundsRel, hbt.symm, hntop]
      · by_cases hyt : y = C.top
        · subst hyt; simp [toF, addBoundsRel, hbt.symm, hntop]
        · simp [toF, addBoundsRel, hbt.symm, hyb, hyt, hntop]
    · by_cases hyb : y = C.bot
      · subst hyb
        have hnbot : ¬ C.before x C.bot := fun h => C.asymm (C.bot_before x hxb) h
        simp [toF, addBoundsRel, hxb, hxt, hnbot]
      · by_cases hyt : y = C.top
        · subst hyt
          have hlt : (eInt ⟨x, hxb, hxt⟩).val + 1 < m + 1 := by
            have := (eInt ⟨x, hxb, hxt⟩).isLt; omega
          simp [toF, addBoundsRel, hxb, hxt, hbt.symm, hlt, C.before_top x hxt]
        · have hxlt : (eInt ⟨x, hxb, hxt⟩).val + 1 ≤ m := by
            have := (eInt ⟨x, hxb, hxt⟩).isLt; omega
          have hylt : (eInt ⟨y, hyb, hyt⟩).val + 1 ≤ m := by
            have := (eInt ⟨y, hyb, hyt⟩).isLt; omega
          simp only [toF, hxb, hxt, hyb, hyt, ↓reduceDIte, addBoundsRel]
          have h0 : ¬ ((eInt ⟨x, hxb, hxt⟩).val + 1 = 0 ∧ 0 < (eInt ⟨y, hyb, hyt⟩).val + 1) := by
            omega
          have h1 : ¬ ((eInt ⟨x, hxb, hxt⟩).val + 1 < m + 1 ∧ (eInt ⟨y, hyb, hyt⟩).val + 1 = m + 1) := by
            omega
          simp only [h0, h1, false_or]
          constructor
          · rintro ⟨_, _, hR⟩
            have hR' : R (eInt ⟨x, hxb, hxt⟩) (eInt ⟨y, hyb, hyt⟩) := by
              convert hR using 1 <;> ext <;> simp
            exact eInt.map_rel_iff.mp hR'
          · intro hC
            refine ⟨⟨by omega, hxlt⟩, ⟨by omega, hylt⟩, ?_⟩
            have hR' : R (eInt ⟨x, hxb, hxt⟩) (eInt ⟨y, hyb, hyt⟩) := eInt.map_rel_iff.mpr hC
            convert hR' using 1 <;> ext <;> simp

def addBoundsRel_congr {m : ℕ} {R S : Fin m → Fin m → Prop} (e : R ≃r S) :
    addBoundsRel R ≃r addBoundsRel S := by
  let toF : Fin (m + 2) → Fin (m + 2) := fun i =>
    if h0 : i.val = 0 then 0
    else if hm : i.val = m + 1 then ⟨m + 1, by omega⟩
    else ⟨(e ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
  let fromF : Fin (m + 2) → Fin (m + 2) := fun i =>
    if h0 : i.val = 0 then 0
    else if hm : i.val = m + 1 then ⟨m + 1, by omega⟩
    else ⟨(e.symm ⟨i.val - 1, by omega⟩).val + 1, by omega⟩
  have hleft : Function.LeftInverse fromF toF := by
    intro i
    by_cases h0 : i.val = 0
    · apply Fin.ext
      simp only [toF, h0, ↓reduceDIte, fromF, Fin.val_zero]
    · by_cases hm : i.val = m + 1
      · apply Fin.ext
        have hne : m + 1 ≠ 0 := by omega
        simp only [toF, h0, ↓reduceDIte]
        simp only [hm, ↓reduceDIte, fromF, hne]
      · have h1 : (e ⟨i.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
        have h2 : (e ⟨i.val - 1, by omega⟩).val + 1 ≠ m + 1 := by
          have := (e ⟨i.val - 1, by omega⟩).isLt; omega
        simp only [toF, h0, hm, ↓reduceDIte, fromF, h1, h2]
        apply Fin.ext
        dsimp only
        have hsub : (⟨(e ⟨i.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin m) =
            e ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp)
        rw [hsub, RelIso.symm_apply_apply]
        dsimp; omega
  have hright : Function.RightInverse fromF toF := by
    intro i
    by_cases h0 : i.val = 0
    · apply Fin.ext
      simp only [fromF, h0, ↓reduceDIte, toF, Fin.val_zero]
    · by_cases hm : i.val = m + 1
      · apply Fin.ext
        have hne : m + 1 ≠ 0 := by omega
        simp only [fromF, h0, ↓reduceDIte]
        simp only [hm, ↓reduceDIte, toF, hne]
      · have h1 : (e.symm ⟨i.val - 1, by omega⟩).val + 1 ≠ 0 := by omega
        have h2 : (e.symm ⟨i.val - 1, by omega⟩).val + 1 ≠ m + 1 := by
          have := (e.symm ⟨i.val - 1, by omega⟩).isLt; omega
        simp only [fromF, h0, hm, ↓reduceDIte, toF, h1, h2]
        apply Fin.ext
        dsimp only
        have hsub : (⟨(e.symm ⟨i.val - 1, by omega⟩).val + 1 - 1, by omega⟩ : Fin m) =
            e.symm ⟨i.val - 1, by omega⟩ := Fin.ext (by dsimp)
        rw [hsub, RelIso.apply_symm_apply]
        dsimp; omega
  refine ⟨⟨toF, fromF, hleft, hright⟩, @fun a b => ?_⟩
  change addBoundsRel S (toF a) (toF b) ↔ addBoundsRel R a b
  by_cases ha0 : a.val = 0
  · by_cases hb0 : b.val = 0
    · simp only [toF, ha0, hb0, ↓reduceDIte, addBoundsRel, Fin.val_zero]
      constructor
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩) <;> omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩) <;> omega
    · by_cases hbm : b.val = m + 1
      · simp only [toF, ha0, ↓reduceDIte]
        simp only [hb0, ↓reduceDIte]
        simp only [hbm, ↓reduceDIte]
        exact ⟨fun _ => Or.inl ⟨ha0, by omega⟩, fun _ => Or.inl ⟨rfl, by dsimp; omega⟩⟩
      · simp only [toF, ha0, hb0, hbm, ↓reduceDIte]
        exact ⟨fun _ => Or.inl ⟨ha0, by omega⟩, fun _ => Or.inl ⟨rfl, by dsimp; omega⟩⟩
  · by_cases ham : a.val = m + 1
    · have hL : ¬ addBoundsRel S (toF a) (toF b) := by
        simp only [toF, ha0, ↓reduceDIte]
        simp only [ham, ↓reduceDIte]
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;> dsimp at h <;> omega
      have hR : ¬ addBoundsRel R a b := by
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;> omega
      exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
    · by_cases hb0 : b.val = 0
      · have hL : ¬ addBoundsRel S (toF a) (toF b) := by
          simp only [toF, ha0, ham, hb0, ↓reduceDIte]
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩) <;> simp at h
        have hR : ¬ addBoundsRel R a b := by
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩) <;> omega
        exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
      · by_cases hbm : b.val = m + 1
        · have hlt1 : (e ⟨a.val - 1, by omega⟩).val + 1 < m + 1 := by
            have := (e ⟨a.val - 1, by omega⟩).isLt; omega
          have hlt2 : a.val < m + 1 := by omega
          simp only [toF, ha0, ham, ↓reduceDIte]
          simp only [hb0, ↓reduceDIte]
          simp only [hbm, ↓reduceDIte]
          exact ⟨fun _ => Or.inr (Or.inl ⟨hlt2, hbm⟩), fun _ => Or.inr (Or.inl ⟨hlt1, rfl⟩)⟩
        · have hltA : (e ⟨a.val - 1, by omega⟩).val + 1 ≤ m := by
            have := (e ⟨a.val - 1, by omega⟩).isLt; omega
          have hltB : (e ⟨b.val - 1, by omega⟩).val + 1 ≤ m := by
            have := (e ⟨b.val - 1, by omega⟩).isLt; omega
          have ha_lt : a.val ≤ m := by omega
          have hb_lt : b.val ≤ m := by omega
          simp only [toF, ha0, ham, hb0, hbm, ↓reduceDIte]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hS⟩)
            · dsimp at h; omega
            · dsimp at h; omega
            · refine Or.inr (Or.inr ⟨⟨by omega, ha_lt⟩, ⟨by omega, hb_lt⟩, ?_⟩)
              have hS' : S (e ⟨a.val - 1, by omega⟩) (e ⟨b.val - 1, by omega⟩) := by
                convert hS using 1 <;> ext <;> simp
              exact e.map_rel_iff.mp hS'
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨_, _, hR⟩)
            · omega
            · omega
            · refine Or.inr (Or.inr ⟨⟨by dsimp; omega, hltA⟩, ⟨by dsimp; omega, hltB⟩, ?_⟩)
              have hS' : S (e ⟨a.val - 1, by omega⟩) (e ⟨b.val - 1, by omega⟩) := e.map_rel_iff.mpr hR
              convert hS' using 1 <;> ext <;> simp

def addBoundsRel_flip {m : ℕ} (R : Fin m → Fin m → Prop) :
    addBoundsRel (flipRel R) ≃r flipRel (addBoundsRel R) := by
  let swapBT : Fin (m + 2) → Fin (m + 2) := fun i =>
    if h0 : i.val = 0 then ⟨m + 1, by omega⟩
    else if hm : i.val = m + 1 then 0
    else i
  have hinv : Function.Involutive swapBT := by
    intro i
    by_cases h0 : i.val = 0
    · apply Fin.ext
      have hne : m + 1 ≠ 0 := by omega
      simp only [swapBT, h0, ↓reduceDIte, hne, Fin.val_zero]
    · by_cases hm : i.val = m + 1
      · apply Fin.ext
        simp only [swapBT, h0, ↓reduceDIte]
        simp only [hm, ↓reduceDIte, Fin.val_zero]
      · simp only [swapBT, h0, hm, ↓reduceDIte]
  refine ⟨⟨swapBT, swapBT, hinv, hinv⟩, @fun a b => ?_⟩
  change addBoundsRel R (swapBT b) (swapBT a) ↔ addBoundsRel (flipRel R) a b
  by_cases ha0 : a.val = 0
  · by_cases hb0 : b.val = 0
    · simp only [swapBT, ha0, hb0, ↓reduceDIte]
      constructor
      · rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;> dsimp at h <;> omega
      · rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨h, _, _⟩) <;> omega
    · by_cases hbm : b.val = m + 1
      · simp only [swapBT, ha0, ↓reduceDIte]
        simp only [hb0, ↓reduceDIte]
        simp only [hbm, ↓reduceDIte]
        exact ⟨fun _ => Or.inl ⟨ha0, by omega⟩, fun _ => Or.inl ⟨rfl, by dsimp; omega⟩⟩
      · simp only [swapBT, ha0, hb0, hbm, ↓reduceDIte]
        exact ⟨fun _ => Or.inl ⟨ha0, by omega⟩, fun _ => Or.inr (Or.inl ⟨by omega, rfl⟩)⟩
  · by_cases ham : a.val = m + 1
    · have hL : ¬ addBoundsRel R (swapBT b) (swapBT a) := by
        simp only [swapBT, ha0, ↓reduceDIte]
        simp only [ham, ↓reduceDIte]
        rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩) <;> simp at h
      have hR : ¬ addBoundsRel (flipRel R) a b := by
        rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;> omega
      exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
    · by_cases hb0 : b.val = 0
      · have hL : ¬ addBoundsRel R (swapBT b) (swapBT a) := by
          simp only [swapBT, ha0, ham, hb0, ↓reduceDIte]
          rintro (⟨h, _⟩ | ⟨h, _⟩ | ⟨⟨_, h⟩, _, _⟩) <;> dsimp at h <;> omega
        have hR : ¬ addBoundsRel (flipRel R) a b := by
          rintro (⟨_, h⟩ | ⟨_, h⟩ | ⟨_, ⟨h, _⟩, _⟩) <;> omega
        exact ⟨fun h => absurd h hL, fun h => absurd h hR⟩
      · by_cases hbm : b.val = m + 1
        · simp only [swapBT, ha0, ham, ↓reduceDIte]
          simp only [hb0, ↓reduceDIte]
          simp only [hbm, ↓reduceDIte]
          exact ⟨fun _ => Or.inr (Or.inl ⟨by omega, hbm⟩), fun _ => Or.inl ⟨rfl, by omega⟩⟩
        · simp only [swapBT, ha0, ham, hb0, hbm, ↓reduceDIte]
          constructor
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨hb, ha, hR⟩)
            · omega
            · omega
            · exact Or.inr (Or.inr ⟨ha, hb, hR⟩)
          · rintro (⟨h, _⟩ | ⟨_, h⟩ | ⟨ha, hb, hR⟩)
            · omega
            · omega
            · exact Or.inr (Or.inr ⟨hb, ha, hR⟩)

theorem addBoundsRel_isoOrDual {m : ℕ} {R S : Fin m → Fin m → Prop}
    (h : IsoOrDual R S) : IsoOrDual (addBoundsRel R) (addBoundsRel S) := by
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl ⟨addBoundsRel_congr e⟩
  · obtain ⟨e⟩ := h
    exact Or.inr ⟨(addBoundsRel_congr e).trans (addBoundsRel_flip S)⟩

/-! ### Exact additive formulas for `chainHistogram` (lengths 2, 3) and `intervalAbundance` on `addBoundsRel` -/

theorem chainHistogram_two_eq {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] :
    chainHistogram r 2 = (Finset.univ.filter fun p : α × α => r p.1 p.2).card := by
  unfold chainHistogram
  symm
  refine Finset.card_bij (fun p _ => [p.1, p.2]) ?_ ?_ ?_
  · intro p hp
    rw [mem_chainWords]
    exact ⟨rfl, by simp [(Finset.mem_filter.mp hp).2]⟩
  · intro p1 _ p2 _ h
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 h.2
  · intro w hw
    rw [mem_chainWords] at hw
    rcases hw with ⟨hlen, hc⟩
    match w, hlen with
    | [a, b], _ =>
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
      exact ⟨(a, b), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩

theorem chainHistogram_three_eq {α : Type*} [Fintype α] [DecidableEq α]
    (r : α → α → Prop) [DecidableRel r] :
    chainHistogram r 3 =
      (Finset.univ.filter fun t : α × α × α => r t.1 t.2.1 ∧ r t.2.1 t.2.2).card := by
  unfold chainHistogram
  symm
  refine Finset.card_bij (fun t _ => [t.1, t.2.1, t.2.2]) ?_ ?_ ?_
  · intro t ht
    rw [mem_chainWords]
    exact ⟨rfl, by simp [(Finset.mem_filter.mp ht).2]⟩
  · intro t1 _ t2 _ h
    simp only [List.cons.injEq, and_true] at h
    exact Prod.ext h.1 (Prod.ext h.2.1 h.2.2)
  · intro w hw
    rw [mem_chainWords] at hw
    rcases hw with ⟨hlen, hc⟩
    match w, hlen with
    | [a, b, c], _ =>
      simp only [List.isChain_cons_cons, List.isChain_singleton, and_true] at hc
      exact ⟨(a, b, c), Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩, rfl⟩

private def embInt {m : ℕ} (i : Fin m) : Fin (m + 2) := ⟨i.val + 1, by omega⟩

private theorem embInt_inj {m : ℕ} : Function.Injective (@embInt m) := by
  intro i j h
  ext
  have := congrArg Fin.val h
  dsimp [embInt] at this
  omega

private theorem addBoundsRel_embInt {m : ℕ} (R : Fin m → Fin m → Prop) (i j : Fin m) :
    addBoundsRel R (embInt i) (embInt j) ↔ R i j := by
  unfold addBoundsRel embInt
  have hi : i.val + 1 ≤ m := by omega
  have hj : j.val + 1 ≤ m := by omega
  have h1 : ¬ (i.val + 1 = 0 ∧ 0 < j.val + 1) := by omega
  have h2 : ¬ (i.val + 1 < m + 1 ∧ j.val + 1 = m + 1) := by omega
  simp only [h1, h2, false_or]
  constructor
  · rintro ⟨_, _, hR⟩
    convert hR using 1 <;> ext <;> simp
  · intro hR
    refine ⟨⟨by omega, hi⟩, ⟨by omega, hj⟩, ?_⟩
    convert hR using 1 <;> ext <;> simp

private theorem addBoundsRel_zero_iff {m : ℕ} (R : Fin m → Fin m → Prop) (b : Fin (m + 2)) :
    addBoundsRel R 0 b ↔ 0 < b.val := by
  unfold addBoundsRel
  simp only [Fin.val_zero, true_and]
  constructor
  · rintro (h | ⟨_, h⟩ | ⟨⟨h, _⟩, _, _⟩) <;> omega
  · intro h
    exact Or.inl h

private theorem addBoundsRel_top_iff {m : ℕ} (R : Fin m → Fin m → Prop) (a : Fin (m + 2)) :
    addBoundsRel R a ⟨m + 1, by omega⟩ ↔ a.val < m + 1 := by
  unfold addBoundsRel
  constructor
  · rintro (⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨_, ⟨_, hb⟩, _⟩) <;> omega
  · intro hlt
    exact Or.inr (Or.inl ⟨hlt, rfl⟩)

private theorem addBoundsRel_fst_lt_top {m : ℕ} {R : Fin m → Fin m → Prop} {a b : Fin (m + 2)}
    (h : addBoundsRel R a b) : a.val < m + 1 := by
  rcases h with ⟨h0, _⟩ | ⟨hlt, _⟩ | ⟨⟨_, ha⟩, _, _⟩ <;> omega

private theorem addBoundsRel_snd_pos {m : ℕ} {R : Fin m → Fin m → Prop} {a b : Fin (m + 2)}
    (h : addBoundsRel R a b) : 0 < b.val := by
  rcases h with ⟨_, h0⟩ | ⟨_, hm⟩ | ⟨_, ⟨hb, _⟩, _⟩ <;> omega

/-- Exact formula for 2-chains in `addBoundsRel R`. -/
theorem chainHistogram_addBounds_two {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    chainHistogram (addBoundsRel R) 2 =
      (Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2).card + 2 * m + 1 := by
  rw [chainHistogram_two_eq]
  let S := Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) => addBoundsRel R p.1 p.2
  let S0 : Finset (Fin (m + 2) × Fin (m + 2)) := {(0, ⟨m + 1, by omega⟩)}
  let S1 : Finset (Fin (m + 2) × Fin (m + 2)) :=
    Finset.univ.image fun j : Fin m => (0, embInt j)
  let S2 : Finset (Fin (m + 2) × Fin (m + 2)) :=
    Finset.univ.image fun i : Fin m => (embInt i, ⟨m + 1, by omega⟩)
  let S3 : Finset (Fin (m + 2) × Fin (m + 2)) :=
    (Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2).image fun p => (embInt p.1, embInt p.2)
  have hS : S = S3 ∪ S1 ∪ S2 ∪ S0 := by
    ext ⟨a, b⟩
    simp only [S, S0, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Finset.mem_singleton, Prod.mk.injEq]
    constructor
    · intro hab
      have ham := addBoundsRel_fst_lt_top hab
      have hb0 := addBoundsRel_snd_pos hab
      by_cases ha0 : a.val = 0
      · have ha : a = 0 := Fin.ext ha0
        subst ha
        by_cases hbm : b.val = m + 1
        · right; exact ⟨rfl, Fin.ext hbm⟩
        · left; left; right
          refine ⟨⟨b.val - 1, by omega⟩, rfl, Fin.ext (by dsimp [embInt]; omega)⟩
      · by_cases hbm : b.val = m + 1
        · left; right
          refine ⟨⟨a.val - 1, by omega⟩, Fin.ext (by dsimp [embInt]; omega), Fin.ext hbm.symm⟩
        · left; left; left
          let ia : Fin m := ⟨a.val - 1, by omega⟩
          let ib : Fin m := ⟨b.val - 1, by omega⟩
          have hae : embInt ia = a := Fin.ext (by dsimp [embInt, ia]; omega)
          have hbe : embInt ib = b := Fin.ext (by dsimp [embInt, ib]; omega)
          refine ⟨(ia, ib), (addBoundsRel_embInt R ia ib).mp (by rwa [hae, hbe]), hae, hbe⟩
    · rintro (((⟨p, hp, rfl, rfl⟩ | ⟨j, rfl, rfl⟩) | ⟨i, rfl, rfl⟩) | ⟨rfl, rfl⟩)
      · exact (addBoundsRel_embInt R p.1 p.2).mpr hp
      · exact (addBoundsRel_zero_iff R (embInt j)).mpr (by dsimp [embInt]; omega)
      · exact (addBoundsRel_top_iff R (embInt i)).mpr (by dsimp [embInt]; omega)
      · exact (addBoundsRel_zero_iff R ⟨m + 1, by omega⟩).mpr (by dsimp; omega)
  have hd31 : Disjoint S3 S1 := by
    rw [Finset.disjoint_left]
    intro p hp3 hp1
    rcases Finset.mem_image.mp hp3 with ⟨q, _, rfl⟩
    rcases Finset.mem_image.mp hp1 with ⟨j, _, h⟩
    have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.1.val) h
    dsimp [embInt] at this; omega
  have hd312 : Disjoint (S3 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro p hp12 hp2
    rcases Finset.mem_image.mp hp2 with ⟨i, _, rfl⟩
    rcases Finset.mem_union.mp hp12 with hp3 | hp1
    · rcases Finset.mem_image.mp hp3 with ⟨q, _, h⟩
      have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.2.val) h
      dsimp [embInt] at this; omega
    · rcases Finset.mem_image.mp hp1 with ⟨j, _, h⟩
      have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.1.val) h
      dsimp [embInt] at this; omega
  have hdall : Disjoint (S3 ∪ S1 ∪ S2) S0 := by
    rw [Finset.disjoint_left]
    intro p hp hp0
    rcases Finset.mem_singleton.mp hp0 with rfl
    rcases Finset.mem_union.mp hp with hp31 | hp2
    · rcases Finset.mem_union.mp hp31 with hp3 | hp1
      · rcases Finset.mem_image.mp hp3 with ⟨q, _, h⟩
        have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.1.val) h
        dsimp [embInt] at this; omega
      · rcases Finset.mem_image.mp hp1 with ⟨j, _, h⟩
        have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.2.val) h
        dsimp [embInt] at this; omega
    · rcases Finset.mem_image.mp hp2 with ⟨i, _, h⟩
      have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.1.val) h
      dsimp [embInt] at this; omega
  have hc0 : S0.card = 1 := Finset.card_singleton _
  have hc1 : S1.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => embInt_inj (Prod.mk.inj h).2),
      Finset.card_univ, Fintype.card_fin]
  have hc2 : S2.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => embInt_inj (Prod.mk.inj h).1),
      Finset.card_univ, Fintype.card_fin]
  have hc3 : S3.card = (Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2).card := by
    rw [Finset.card_image_of_injective _ (fun a b h =>
      Prod.ext (embInt_inj (Prod.mk.inj h).1) (embInt_inj (Prod.mk.inj h).2))]
  change S.card = _
  rw [hS, Finset.card_union_of_disjoint hdall, Finset.card_union_of_disjoint hd312,
    Finset.card_union_of_disjoint hd31, hc0, hc1, hc2, hc3]
  omega

/-- Exact formula for 3-chains in `addBoundsRel R`. -/
theorem chainHistogram_addBounds_three {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    chainHistogram (addBoundsRel R) 3 =
      (Finset.univ.filter fun t : Fin m × Fin m × Fin m => R t.1 t.2.1 ∧ R t.2.1 t.2.2).card +
      2 * (Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2).card + m := by
  rw [chainHistogram_three_eq]
  let S := Finset.univ.filter fun t : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) =>
    addBoundsRel R t.1 t.2.1 ∧ addBoundsRel R t.2.1 t.2.2
  let E := Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2
  let T := Finset.univ.filter fun t : Fin m × Fin m × Fin m => R t.1 t.2.1 ∧ R t.2.1 t.2.2
  let S0 : Finset (Fin (m + 2) × Fin (m + 2) × Fin (m + 2)) :=
    Finset.univ.image fun i : Fin m => (0, embInt i, ⟨m + 1, by omega⟩)
  let S1 : Finset (Fin (m + 2) × Fin (m + 2) × Fin (m + 2)) :=
    E.image fun p => (0, embInt p.1, embInt p.2)
  let S2 : Finset (Fin (m + 2) × Fin (m + 2) × Fin (m + 2)) :=
    E.image fun p => (embInt p.1, embInt p.2, ⟨m + 1, by omega⟩)
  let S3 : Finset (Fin (m + 2) × Fin (m + 2) × Fin (m + 2)) :=
    T.image fun t => (embInt t.1, embInt t.2.1, embInt t.2.2)
  have hS : S = S3 ∪ S1 ∪ S2 ∪ S0 := by
    ext ⟨a, b, c⟩
    simp only [S, S0, S1, S2, S3, E, T, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hbc⟩
      have ham := addBoundsRel_fst_lt_top hab
      have hb0 := addBoundsRel_snd_pos hab
      have hbm := addBoundsRel_fst_lt_top hbc
      have hc0 := addBoundsRel_snd_pos hbc
      let ib : Fin m := ⟨b.val - 1, by omega⟩
      have hbe : embInt ib = b := Fin.ext (by dsimp [embInt, ib]; omega)
      by_cases ha0 : a.val = 0
      · have ha : a = 0 := Fin.ext ha0
        subst ha
        by_cases hcm : c.val = m + 1
        · right
          exact ⟨ib, rfl, hbe, Fin.ext hcm.symm⟩
        · let ic : Fin m := ⟨c.val - 1, by omega⟩
          have hce : embInt ic = c := Fin.ext (by dsimp [embInt, ic]; omega)
          left; left; right
          exact ⟨(ib, ic), (addBoundsRel_embInt R ib ic).mp (by rwa [hbe, hce]), rfl, hbe, hce⟩
      · let ia : Fin m := ⟨a.val - 1, by omega⟩
        have hae : embInt ia = a := Fin.ext (by dsimp [embInt, ia]; omega)
        have hRab : R ia ib := (addBoundsRel_embInt R ia ib).mp (by rwa [hae, hbe])
        by_cases hcm : c.val = m + 1
        · left; right
          exact ⟨(ia, ib), hRab, hae, hbe, Fin.ext hcm.symm⟩
        · let ic : Fin m := ⟨c.val - 1, by omega⟩
          have hce : embInt ic = c := Fin.ext (by dsimp [embInt, ic]; omega)
          have hRbc : R ib ic := (addBoundsRel_embInt R ib ic).mp (by rwa [hbe, hce])
          left; left; left
          exact ⟨(ia, ib, ic), ⟨hRab, hRbc⟩, hae, hbe, hce⟩
    · rintro (((⟨t, ht, rfl, rfl, rfl⟩ | ⟨p, hp, rfl, rfl, rfl⟩) | ⟨p, hp, rfl, rfl, rfl⟩) |
        ⟨i, rfl, rfl, rfl⟩)
      · exact ⟨(addBoundsRel_embInt R t.1 t.2.1).mpr ht.1,
          (addBoundsRel_embInt R t.2.1 t.2.2).mpr ht.2⟩
      · exact ⟨(addBoundsRel_zero_iff R (embInt p.1)).mpr (by dsimp [embInt]; omega),
          (addBoundsRel_embInt R p.1 p.2).mpr hp⟩
      · exact ⟨(addBoundsRel_embInt R p.1 p.2).mpr hp,
          (addBoundsRel_top_iff R (embInt p.2)).mpr (by dsimp [embInt]; omega)⟩
      · exact ⟨(addBoundsRel_zero_iff R (embInt i)).mpr (by dsimp [embInt]; omega),
          (addBoundsRel_top_iff R (embInt i)).mpr (by dsimp [embInt]; omega)⟩
  have hd31 : Disjoint S3 S1 := by
    rw [Finset.disjoint_left]
    intro x h3 h1
    rcases Finset.mem_image.mp h3 with ⟨t, _, rfl⟩
    rcases Finset.mem_image.mp h1 with ⟨p, _, h⟩
    have := congrArg (fun y : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) => y.1.val) h
    dsimp [embInt] at this; omega
  have hd312 : Disjoint (S3 ∪ S1) S2 := by
    rw [Finset.disjoint_left]
    intro x h12 h2
    rcases Finset.mem_image.mp h2 with ⟨p, _, rfl⟩
    rcases Finset.mem_union.mp h12 with h3 | h1
    · rcases Finset.mem_image.mp h3 with ⟨t, _, h⟩
      have := congrArg (fun y : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) => y.2.2.val) h
      dsimp [embInt] at this; omega
    · rcases Finset.mem_image.mp h1 with ⟨q, _, h⟩
      have := congrArg (fun y : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) => y.1.val) h
      dsimp [embInt] at this; omega
  have hdall : Disjoint (S3 ∪ S1 ∪ S2) S0 := by
    rw [Finset.disjoint_left]
    intro x h h0
    rcases Finset.mem_image.mp h0 with ⟨i, _, rfl⟩
    rcases Finset.mem_union.mp h with h31 | h2
    · rcases Finset.mem_union.mp h31 with h3 | h1
      · rcases Finset.mem_image.mp h3 with ⟨t, _, h⟩
        have := congrArg (fun y : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) => y.1.val) h
        dsimp [embInt] at this; omega
      · rcases Finset.mem_image.mp h1 with ⟨p, _, h⟩
        have := congrArg (fun y : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) => y.2.2.val) h
        dsimp [embInt] at this; omega
    · rcases Finset.mem_image.mp h2 with ⟨p, _, h⟩
      have := congrArg (fun y : Fin (m + 2) × Fin (m + 2) × Fin (m + 2) => y.1.val) h
      dsimp [embInt] at this; omega
  have hc0 : S0.card = m := by
    rw [Finset.card_image_of_injective _ (fun a b h => embInt_inj (Prod.mk.inj (Prod.mk.inj h).2).1),
      Finset.card_univ, Fintype.card_fin]
  have hc1 : S1.card = E.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have h2 := Prod.mk.inj (Prod.mk.inj h).2
      exact Prod.ext (embInt_inj h2.1) (embInt_inj h2.2))]
  have hc2 : S2.card = E.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have h1 := Prod.mk.inj h
      exact Prod.ext (embInt_inj h1.1) (embInt_inj (Prod.mk.inj h1.2).1))]
  have hc3 : S3.card = T.card := by
    rw [Finset.card_image_of_injective _ (fun a b h => by
      have h1 := Prod.mk.inj h
      have h2 := Prod.mk.inj h1.2
      exact Prod.ext (embInt_inj h1.1) (Prod.ext (embInt_inj h2.1) (embInt_inj h2.2)))]
  change S.card = T.card + 2 * E.card + m
  rw [hS, Finset.card_union_of_disjoint hdall, Finset.card_union_of_disjoint hd312,
    Finset.card_union_of_disjoint hd31, hc0, hc1, hc2, hc3]
  omega

private theorem intervalPoints_addBounds_bot_top {m : ℕ} (R : Fin m → Fin m → Prop)
    [DecidableRel R] :
    (intervalPoints (addBoundsRel R) 0 ⟨m + 1, by omega⟩).card = m := by
  have h : intervalPoints (addBoundsRel R) 0 ⟨m + 1, by omega⟩ =
      (Finset.univ : Finset (Fin m)).image embInt := by
    ext z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, addBoundsRel_zero_iff, addBoundsRel_top_iff]
    constructor
    · rintro ⟨h0, hm⟩
      exact ⟨⟨z.val - 1, by omega⟩, Fin.ext (by dsimp [embInt]; omega)⟩
    · rintro ⟨i, rfl⟩
      dsimp [embInt]; omega
  rw [h, Finset.card_image_of_injective _ embInt_inj, Finset.card_univ, Fintype.card_fin]

private theorem intervalPoints_addBounds_bot_int {m : ℕ} (R : Fin m → Fin m → Prop)
    [DecidableRel R] (j : Fin m) :
    (intervalPoints (addBoundsRel R) 0 (embInt j)).card = inDeg R j := by
  unfold inDeg
  have h : intervalPoints (addBoundsRel R) 0 (embInt j) =
      (Finset.univ.filter fun i : Fin m => R i j).image embInt := by
    ext z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, addBoundsRel_zero_iff]
    constructor
    · rintro ⟨hz0, hzj⟩
      have hzm := addBoundsRel_fst_lt_top hzj
      let iz : Fin m := ⟨z.val - 1, by omega⟩
      have hze : embInt iz = z := Fin.ext (by dsimp [embInt, iz]; omega)
      exact ⟨iz, (addBoundsRel_embInt R iz j).mp (by rwa [hze]), hze⟩
    · rintro ⟨i, hij, rfl⟩
      exact ⟨by dsimp [embInt]; omega, (addBoundsRel_embInt R i j).mpr hij⟩
  rw [h, Finset.card_image_of_injective _ embInt_inj]

private theorem intervalPoints_addBounds_int_top {m : ℕ} (R : Fin m → Fin m → Prop)
    [DecidableRel R] (i : Fin m) :
    (intervalPoints (addBoundsRel R) (embInt i) ⟨m + 1, by omega⟩).card = outDeg R i := by
  unfold outDeg
  have h : intervalPoints (addBoundsRel R) (embInt i) ⟨m + 1, by omega⟩ =
      (Finset.univ.filter fun j : Fin m => R i j).image embInt := by
    ext z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_image, addBoundsRel_top_iff]
    constructor
    · rintro ⟨hiz, hzm⟩
      have hz0 := addBoundsRel_snd_pos hiz
      let iz : Fin m := ⟨z.val - 1, by omega⟩
      have hze : embInt iz = z := Fin.ext (by dsimp [embInt, iz]; omega)
      exact ⟨iz, (addBoundsRel_embInt R i iz).mp (by rwa [hze]), hze⟩
    · rintro ⟨j, hij, rfl⟩
      exact ⟨(addBoundsRel_embInt R i j).mpr hij, by dsimp [embInt]; omega⟩
  rw [h, Finset.card_image_of_injective _ embInt_inj]

private theorem intervalPoints_addBounds_int_int {m : ℕ} (R : Fin m → Fin m → Prop)
    [DecidableRel R] (i j : Fin m) :
    (intervalPoints (addBoundsRel R) (embInt i) (embInt j)).card = (intervalPoints R i j).card := by
  have h : intervalPoints (addBoundsRel R) (embInt i) (embInt j) =
      (intervalPoints R i j).image embInt := by
    ext z
    simp only [intervalPoints, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · rintro ⟨hiz, hzj⟩
      have hz0 := addBoundsRel_snd_pos hiz
      have hzm := addBoundsRel_fst_lt_top hzj
      let iz : Fin m := ⟨z.val - 1, by omega⟩
      have hze : embInt iz = z := Fin.ext (by dsimp [embInt, iz]; omega)
      exact ⟨iz, ⟨(addBoundsRel_embInt R i iz).mp (by rwa [hze]),
        (addBoundsRel_embInt R iz j).mp (by rwa [hze])⟩, hze⟩
    · rintro ⟨k, ⟨hik, hkj⟩, rfl⟩
      exact ⟨(addBoundsRel_embInt R i k).mpr hik, (addBoundsRel_embInt R k j).mpr hkj⟩
  rw [h, Finset.card_image_of_injective _ embInt_inj]

/-- Exact formula for interval abundance of `addBoundsRel R` for `k < m`. -/
theorem intervalAbundance_addBounds_lt {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    {k : ℕ} (hk : k < m) :
    intervalAbundance (addBoundsRel R) k =
      (Finset.univ.filter fun j : Fin m => inDeg R j = k).card +
      (Finset.univ.filter fun i : Fin m => outDeg R i = k).card +
      intervalAbundance R k := by
  unfold intervalAbundance
  let S := Finset.univ.filter fun p : Fin (m + 2) × Fin (m + 2) =>
    addBoundsRel R p.1 p.2 ∧ (intervalPoints (addBoundsRel R) p.1 p.2).card = k
  let S1 : Finset (Fin (m + 2) × Fin (m + 2)) :=
    (Finset.univ.filter fun j : Fin m => inDeg R j = k).image fun j => (0, embInt j)
  let S2 : Finset (Fin (m + 2) × Fin (m + 2)) :=
    (Finset.univ.filter fun i : Fin m => outDeg R i = k).image fun i =>
      (embInt i, ⟨m + 1, by omega⟩)
  let S3 : Finset (Fin (m + 2) × Fin (m + 2)) :=
    (Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2 ∧ (intervalPoints R p.1 p.2).card = k).image
      fun p => (embInt p.1, embInt p.2)
  have hS : S = S1 ∪ S2 ∪ S3 := by
    ext ⟨a, b⟩
    simp only [S, S1, S2, S3, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_union, Finset.mem_image, Prod.mk.injEq]
    constructor
    · rintro ⟨hab, hcard⟩
      have ham := addBoundsRel_fst_lt_top hab
      have hb0 := addBoundsRel_snd_pos hab
      by_cases ha0 : a.val = 0
      · have ha : a = 0 := Fin.ext ha0
        subst ha
        by_cases hbm : b.val = m + 1
        · exfalso
          have hb : b = ⟨m + 1, by omega⟩ := Fin.ext hbm
          rw [hb, intervalPoints_addBounds_bot_top] at hcard
          omega
        · let ib : Fin m := ⟨b.val - 1, by omega⟩
          have hbe : embInt ib = b := Fin.ext (by dsimp [embInt, ib]; omega)
          left; left
          refine ⟨ib, ?_, rfl, hbe⟩
          rw [← intervalPoints_addBounds_bot_int R ib, hbe]
          exact hcard
      · let ia : Fin m := ⟨a.val - 1, by omega⟩
        have hae : embInt ia = a := Fin.ext (by dsimp [embInt, ia]; omega)
        by_cases hbm : b.val = m + 1
        · left; right
          have hb : b = ⟨m + 1, by omega⟩ := Fin.ext hbm
          refine ⟨ia, ?_, hae, hb.symm⟩
          rw [← intervalPoints_addBounds_int_top R ia, hae, ← hb]
          exact hcard
        · let ib : Fin m := ⟨b.val - 1, by omega⟩
          have hbe : embInt ib = b := Fin.ext (by dsimp [embInt, ib]; omega)
          right
          refine ⟨(ia, ib), ⟨(addBoundsRel_embInt R ia ib).mp (by rwa [hae, hbe]), ?_⟩, hae, hbe⟩
          rw [← intervalPoints_addBounds_int_int R ia ib, hae, hbe]
          exact hcard
    · rintro ((⟨j, hj, rfl, rfl⟩ | ⟨i, hi, rfl, rfl⟩) | ⟨p, ⟨hp, hc⟩, rfl, rfl⟩)
      · exact ⟨(addBoundsRel_zero_iff R (embInt j)).mpr (by dsimp [embInt]; omega),
          (intervalPoints_addBounds_bot_int R j).trans hj⟩
      · exact ⟨(addBoundsRel_top_iff R (embInt i)).mpr (by dsimp [embInt]; omega),
          (intervalPoints_addBounds_int_top R i).trans hi⟩
      · exact ⟨(addBoundsRel_embInt R p.1 p.2).mpr hp,
          (intervalPoints_addBounds_int_int R p.1 p.2).trans hc⟩
  have hd12 : Disjoint S1 S2 := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    rcases Finset.mem_image.mp h1 with ⟨j, _, rfl⟩
    rcases Finset.mem_image.mp h2 with ⟨i, _, h⟩
    have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.1.val) h
    dsimp [embInt] at this; omega
  have hd123 : Disjoint (S1 ∪ S2) S3 := by
    rw [Finset.disjoint_left]
    intro p h12 h3
    rcases Finset.mem_image.mp h3 with ⟨q, _, rfl⟩
    rcases Finset.mem_union.mp h12 with h1 | h2
    · rcases Finset.mem_image.mp h1 with ⟨j, _, h⟩
      have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.1.val) h
      dsimp [embInt] at this; omega
    · rcases Finset.mem_image.mp h2 with ⟨i, _, h⟩
      have := congrArg (fun x : Fin (m + 2) × Fin (m + 2) => x.2.val) h
      dsimp [embInt] at this; omega
  have hc1 : S1.card = (Finset.univ.filter fun j : Fin m => inDeg R j = k).card :=
    Finset.card_image_of_injective _ (fun a b h => embInt_inj (Prod.mk.inj h).2)
  have hc2 : S2.card = (Finset.univ.filter fun i : Fin m => outDeg R i = k).card :=
    Finset.card_image_of_injective _ (fun a b h => embInt_inj (Prod.mk.inj h).1)
  have hc3 : S3.card =
      (Finset.univ.filter fun p : Fin m × Fin m => R p.1 p.2 ∧ (intervalPoints R p.1 p.2).card = k).card :=
    Finset.card_image_of_injective _ (fun a b h =>
      Prod.ext (embInt_inj (Prod.mk.inj h).1) (embInt_inj (Prod.mk.inj h).2))
  change S.card = _
  rw [hS, Finset.card_union_of_disjoint hd123, Finset.card_union_of_disjoint hd12, hc1, hc2, hc3]

/-! ## Section 5: Kernel-checked classification for `n <= 6` and `n = 7` -/

private def b2n (b : Bool) : ℕ := if b then 1 else 0

private def allBool (f : Bool → Bool) : Bool := f false && f true

private theorem allBool_sound {f : Bool → Bool} (h : allBool f = true) (b : Bool) :
    f b = true := by
  cases b <;> simp_all [allBool]

/-! ### Small cases: `n = 1, 2, 3, 4` -/

theorem bounded_one_unique (A B : BoundedCausalSet (Fin 1)) :
    Nonempty (A.before ≃r B.before) := by
  refine ⟨{ toEquiv := Equiv.refl (Fin 1), map_rel_iff' := @fun a b => ?_ }⟩
  have ha : a = b := Subsingleton.elim a b
  subst ha
  exact ⟨fun h => False.elim (B.irrefl a h), fun h => False.elim (A.irrefl a h)⟩

theorem bounded_two_unique (A B : BoundedCausalSet (Fin 2)) :
    Nonempty (A.before ≃r B.before) := by
  obtain ⟨RA, _, _, ⟨eA⟩⟩ := A.exists_iso_addBounds (m := 0) (by simp)
  obtain ⟨RB, _, _, ⟨eB⟩⟩ := B.exists_iso_addBounds (m := 0) (by simp)
  have hR : RA ≃r RB := ⟨Equiv.refl (Fin 0), @fun i => Fin.elim0 i⟩
  exact ⟨(eA.trans (addBoundsRel_congr hR)).trans eB.symm⟩

theorem bounded_three_unique (A B : BoundedCausalSet (Fin 3)) :
    Nonempty (A.before ≃r B.before) := by
  obtain ⟨RA, hA, _, ⟨eA⟩⟩ := A.exists_iso_addBounds (m := 1) (by simp)
  obtain ⟨RB, hB, _, ⟨eB⟩⟩ := B.exists_iso_addBounds (m := 1) (by simp)
  have hR : RA ≃r RB :=
    ⟨Equiv.refl (Fin 1), @fun i j => by
      have hi : i = j := Subsingleton.elim i j
      subst hi
      exact ⟨fun h => absurd (hB i i h) (lt_irrefl i), fun h => absurd (hA i i h) (lt_irrefl i)⟩⟩
  exact ⟨(eA.trans (addBoundsRel_congr hR)).trans eB.symm⟩

theorem bounded_four_unique (A B : BoundedCausalSet (Fin 4))
    [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k) :
    Nonempty (A.before ≃r B.before) := by
  classical
  obtain ⟨RA, hA, _, ⟨eA⟩⟩ := A.exists_iso_addBounds (m := 2) (by simp)
  obtain ⟨RB, hB, _, ⟨eB⟩⟩ := B.exists_iso_addBounds (m := 2) (by simp)
  have hcA := (chainHistogram_congr eA 2).symm.trans ((hch 2).trans (chainHistogram_congr eB 2))
  rw [chainHistogram_addBounds_two, chainHistogram_addBounds_two] at hcA
  have hcard : (Finset.univ.filter fun p : Fin 2 × Fin 2 => RA p.1 p.2).card =
      (Finset.univ.filter fun p : Fin 2 × Fin 2 => RB p.1 p.2).card := by omega
  have hsubA : (Finset.univ.filter fun p : Fin 2 × Fin 2 => RA p.1 p.2) =
      if RA 0 1 then {(0, 1)} else ∅ := by
    by_cases h01 : RA 0 1 <;>
    · ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [h01]
      all_goals exact fun h => absurd (hA _ _ h) (by decide)
  have hsubB : (Finset.univ.filter fun p : Fin 2 × Fin 2 => RB p.1 p.2) =
      if RB 0 1 then {(0, 1)} else ∅ := by
    by_cases h01 : RB 0 1 <;>
    · ext ⟨i, j⟩
      fin_cases i <;> fin_cases j <;> simp [h01]
      all_goals exact fun h => absurd (hB _ _ h) (by decide)
  rw [hsubA, hsubB] at hcard
  have h01 : RA 0 1 ↔ RB 0 1 := by
    by_cases h1 : RA 0 1 <;> by_cases h2 : RB 0 1 <;> simp_all
  have hR : RA ≃r RB :=
    ⟨Equiv.refl (Fin 2), @fun i j => by
      fin_cases i <;> fin_cases j
      · exact ⟨fun h => absurd (hB 0 0 h) (by decide), fun h => absurd (hA 0 0 h) (by decide)⟩
      · exact h01.symm
      · exact ⟨fun h => absurd (hB 1 0 h) (by decide), fun h => absurd (hA 1 0 h) (by decide)⟩
      · exact ⟨fun h => absurd (hB 1 1 h) (by decide), fun h => absurd (hA 1 1 h) (by decide)⟩⟩
  exact ⟨(eA.trans (addBoundsRel_congr hR)).trans eB.symm⟩

/-! ### Case `n = 5` (`m = 3` interior events, 4 classes up to `IsoOrDual`) -/

private structure Mask3 where
  e01 : Bool
  e02 : Bool
  e12 : Bool
  deriving DecidableEq

private def Mask3.edge (m : Mask3) (i j : Fin 3) : Bool :=
  match i.val, j.val with
  | 0, 1 => m.e01
  | 0, 2 => m.e02
  | 1, 2 => m.e12
  | _, _ => false

private def Mask3.rel (m : Mask3) (i j : Fin 3) : Prop := m.edge i j = true

private instance (m : Mask3) : DecidableRel m.rel :=
  fun i j => inferInstanceAs (Decidable (m.edge i j = true))

private def Mask3.isTrans (m : Mask3) : Bool :=
  !(m.e01 && m.e12) || m.e02

private def Mask3.c2 (m : Mask3) : ℕ :=
  b2n m.e01 + b2n m.e02 + b2n m.e12 + 7

private def Mask3.ofRel (R : Fin 3 → Fin 3 → Prop) [DecidableRel R] : Mask3 :=
  ⟨decide (R 0 1), decide (R 0 2), decide (R 1 2)⟩

private theorem Mask3.ofRel_rel {R : Fin 3 → Fin 3 → Prop} [DecidableRel R]
    (hup : ∀ i j, R i j → i < j) (i j : Fin 3) : (Mask3.ofRel R).rel i j ↔ R i j := by
  fin_cases i <;> fin_cases j <;> simp [Mask3.ofRel, Mask3.rel, Mask3.edge]
  all_goals intro h; exact absurd (hup _ _ h) (by decide)

private theorem Mask3.ofRel_isTrans {R : Fin 3 → Fin 3 → Prop} [DecidableRel R]
    (htrans : ∀ i j k, R i j → R j k → R i k) : (Mask3.ofRel R).isTrans = true := by
  unfold Mask3.isTrans Mask3.ofRel
  by_cases h01 : R 0 1 <;> by_cases h12 : R 1 2 <;> simp [h01, h12]
  exact htrans 0 1 2 h01 h12

private theorem Mask3.c2_eq (m : Mask3) : chainHistogram (addBoundsRel m.rel) 2 = m.c2 := by
  rw [chainHistogram_addBounds_two]
  have h : (Finset.univ.filter fun p : Fin 3 × Fin 3 => m.rel p.1 p.2).card =
      b2n m.e01 + b2n m.e02 + b2n m.e12 := by
    cases m; rename_i a b c; cases a <;> cases b <;> cases c <;> decide
  rw [h]
  unfold Mask3.c2
  omega

private def rep3 : ℕ → Option Mask3
  | 7 => some ⟨false, false, false⟩
  | 8 => some ⟨true, false, false⟩
  | 9 => some ⟨true, true, false⟩
  | 10 => some ⟨true, true, true⟩
  | _ => none

private structure Perm3 where
  p0 : Fin 3
  p1 : Fin 3
  p2 : Fin 3
  deriving DecidableEq

private def Perm3.apply (p : Perm3) : Fin 3 → Fin 3
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2

private def Perm3.isBij (p : Perm3) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p1 != p.p2

private def isIso3 (r1 r2 : Fin 3 → Fin 3 → Bool) (p : Perm3) : Bool :=
  p.isBij &&
  (r1 0 0 == r2 (p.apply 0) (p.apply 0)) && (r1 0 1 == r2 (p.apply 0) (p.apply 1)) &&
  (r1 0 2 == r2 (p.apply 0) (p.apply 2)) && (r1 1 0 == r2 (p.apply 1) (p.apply 0)) &&
  (r1 1 1 == r2 (p.apply 1) (p.apply 1)) && (r1 1 2 == r2 (p.apply 1) (p.apply 2)) &&
  (r1 2 0 == r2 (p.apply 2) (p.apply 0)) && (r1 2 1 == r2 (p.apply 2) (p.apply 1)) &&
  (r1 2 2 == r2 (p.apply 2) (p.apply 2))

private noncomputable def isIso3_sound {r1 r2 : Fin 3 → Fin 3 → Bool} {p : Perm3}
    (h : isIso3 r1 r2 p = true) :
    (fun i j => r1 i j = true) ≃r (fun i j => r2 i j = true) := by
  simp only [isIso3, Perm3.isBij, Bool.and_eq_true, bne_iff_ne, beq_iff_eq] at h
  rcases h with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h12⟩, e00⟩, e01⟩, e02⟩, e10⟩, e11⟩, e12⟩, e20⟩, e21⟩, e22⟩
  have hinj : Function.Injective p.apply := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Perm3.apply] at hij ⊢
    · exact absurd hij h01
    · exact absurd hij h02
    · exact absurd hij.symm h01
    · exact absurd hij h12
    · exact absurd hij.symm h02
    · exact absurd hij.symm h12
  refine ⟨Equiv.ofBijective p.apply ⟨hinj, Finite.surjective_of_injective hinj⟩, @fun i j => ?_⟩
  fin_cases i <;> fin_cases j <;> simp [Equiv.ofBijective, e00, e01, e02, e10, e11, e12, e20, e21, e22]

private def allPerms3 : List Perm3 :=
  [⟨0,1,2⟩, ⟨0,2,1⟩, ⟨1,0,2⟩, ⟨1,2,0⟩, ⟨2,0,1⟩, ⟨2,1,0⟩]

private def hasIso3 (r1 r2 : Fin 3 → Fin 3 → Bool) : Bool :=
  allPerms3.any (isIso3 r1 r2)

private theorem hasIso3_sound {r1 r2 : Fin 3 → Fin 3 → Bool} (h : hasIso3 r1 r2 = true) :
    Nonempty ((fun i j => r1 i j = true) ≃r (fun i j => r2 i j = true)) := by
  rcases List.any_eq_true.mp h with ⟨p, _, hp⟩
  exact ⟨isIso3_sound hp⟩

private def checkMask3 (m : Mask3) : Bool :=
  if !m.isTrans then true
  else
    match rep3 m.c2 with
    | none => false
    | some r => hasIso3 m.edge r.edge || hasIso3 m.edge (fun i j => r.edge j i)

private theorem checkMask3_all (m : Mask3) : checkMask3 m = true := by
  cases m; rename_i a b c; cases a <;> cases b <;> cases c <;> rfl

theorem bounded_five_unique_isoOrDual (A B : BoundedCausalSet (Fin 5))
    [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k) :
    IsoOrDual A.before B.before := by
  classical
  obtain ⟨RA, hA, htA, ⟨eA⟩⟩ := A.exists_iso_addBounds (m := 3) (by simp)
  obtain ⟨RB, hB, htB, ⟨eB⟩⟩ := B.exists_iso_addBounds (m := 3) (by simp)
  let mA := Mask3.ofRel RA
  let mB := Mask3.ofRel RB
  have eRA : RA ≃r mA.rel := ⟨Equiv.refl _, @fun i j => Mask3.ofRel_rel hA i j⟩
  have eRB : RB ≃r mB.rel := ⟨Equiv.refl _, @fun i j => Mask3.ofRel_rel hB i j⟩
  have eA' : A.before ≃r addBoundsRel mA.rel := eA.trans (addBoundsRel_congr eRA)
  have eB' : B.before ≃r addBoundsRel mB.rel := eB.trans (addBoundsRel_congr eRB)
  have hc2 : mA.c2 = mB.c2 := by
    rw [← Mask3.c2_eq mA, ← Mask3.c2_eq mB, ← chainHistogram_congr eA' 2,
      ← chainHistogram_congr eB' 2, hch 2]
  have htA' : mA.isTrans = true := Mask3.ofRel_isTrans htA
  have htB' : mB.isTrans = true := Mask3.ofRel_isTrans htB
  have hckA := checkMask3_all mA
  have hckB := checkMask3_all mB
  simp only [checkMask3, htA', htB', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hckA hckB
  rw [hc2] at hckA
  cases hrep : rep3 mB.c2 with
  | none => simp [hrep] at hckA
  | some r =>
    simp only [hrep, Bool.or_eq_true] at hckA hckB
    have hIsoA : IsoOrDual mA.rel r.rel := by
      rcases hckA with h | h
      · exact Or.inl (hasIso3_sound h)
      · exact Or.inr (hasIso3_sound h)
    have hIsoB : IsoOrDual mB.rel r.rel := by
      rcases hckB with h | h
      · exact Or.inl (hasIso3_sound h)
      · exact Or.inr (hasIso3_sound h)
    exact (IsoOrDual.trans (Or.inl ⟨eA'⟩)
      (addBoundsRel_isoOrDual (hIsoA.trans hIsoB.symm))).trans (Or.inl ⟨eB'.symm⟩)

/-! ### Case `n = 6` (`m = 4` interior events, 12 classes up to `IsoOrDual`) -/

private structure Mask4 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e12 : Bool
  e13 : Bool
  e23 : Bool
  deriving DecidableEq

private def Mask4.edge (m : Mask4) (i j : Fin 4) : Bool :=
  match i.val, j.val with
  | 0, 1 => m.e01
  | 0, 2 => m.e02
  | 0, 3 => m.e03
  | 1, 2 => m.e12
  | 1, 3 => m.e13
  | 2, 3 => m.e23
  | _, _ => false

private def Mask4.rel (m : Mask4) (i j : Fin 4) : Prop := m.edge i j = true

private instance (m : Mask4) : DecidableRel m.rel :=
  fun i j => inferInstanceAs (Decidable (m.edge i j = true))

private def Mask4.isTrans (m : Mask4) : Bool :=
  (!(m.e01 && m.e12) || m.e02) &&
  (!(m.e01 && m.e13) || m.e03) &&
  (!(m.e02 && m.e23) || m.e03) &&
  (!(m.e12 && m.e23) || m.e13)

private def Mask4.ofRel (R : Fin 4 → Fin 4 → Prop) [DecidableRel R] : Mask4 :=
  ⟨decide (R 0 1), decide (R 0 2), decide (R 0 3),
   decide (R 1 2), decide (R 1 3), decide (R 2 3)⟩

private theorem Mask4.ofRel_rel {R : Fin 4 → Fin 4 → Prop} [DecidableRel R]
    (hup : ∀ i j, R i j → i < j) (i j : Fin 4) : (Mask4.ofRel R).rel i j ↔ R i j := by
  fin_cases i <;> fin_cases j <;> simp [Mask4.ofRel, Mask4.rel, Mask4.edge]
  all_goals intro h; exact absurd (hup _ _ h) (by decide)

private theorem Mask4.ofRel_isTrans {R : Fin 4 → Fin 4 → Prop} [DecidableRel R]
    (htrans : ∀ i j k, R i j → R j k → R i k) : (Mask4.ofRel R).isTrans = true := by
  unfold Mask4.isTrans Mask4.ofRel
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
  · by_cases h1 : R 0 1 <;> by_cases h2 : R 1 2 <;> simp [h1, h2]
    exact htrans 0 1 2 h1 h2
  · by_cases h1 : R 0 1 <;> by_cases h2 : R 1 3 <;> simp [h1, h2]
    exact htrans 0 1 3 h1 h2
  · by_cases h1 : R 0 2 <;> by_cases h2 : R 2 3 <;> simp [h1, h2]
    exact htrans 0 2 3 h1 h2
  · by_cases h1 : R 1 2 <;> by_cases h2 : R 2 3 <;> simp [h1, h2]
    exact htrans 1 2 3 h1 h2

private def Mask4.edges (m : Mask4) : ℕ :=
  b2n m.e01 + b2n m.e02 + b2n m.e03 + b2n m.e12 + b2n m.e13 + b2n m.e23

private def Mask4.tri3 (m : Mask4) : ℕ :=
  b2n (m.e01 && m.e12) + b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23) + b2n (m.e12 && m.e23)

private def Mask4.c2 (m : Mask4) : ℕ := m.edges + 9
private def Mask4.c3 (m : Mask4) : ℕ := m.tri3 + 2 * m.edges + 4

private def Mask4.inDegNat (m : Mask4) : Fin 4 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => b2n m.e01
  | ⟨2, _⟩ => b2n m.e02 + b2n m.e12
  | ⟨3, _⟩ => b2n m.e03 + b2n m.e13 + b2n m.e23

private def Mask4.outDegNat (m : Mask4) : Fin 4 → ℕ
  | ⟨0, _⟩ => b2n m.e01 + b2n m.e02 + b2n m.e03
  | ⟨1, _⟩ => b2n m.e12 + b2n m.e13
  | ⟨2, _⟩ => b2n m.e23
  | ⟨3, _⟩ => 0

private def Mask4.ivCount (m : Mask4) (k : ℕ) : ℕ :=
  let eqk (n : ℕ) : ℕ := if n = k then 1 else 0
  let edgek (b : Bool) (n : ℕ) : ℕ := if b && n == k then 1 else 0
  (eqk (m.inDegNat 0) + eqk (m.inDegNat 1) + eqk (m.inDegNat 2) + eqk (m.inDegNat 3)) +
  (eqk (m.outDegNat 0) + eqk (m.outDegNat 1) + eqk (m.outDegNat 2) + eqk (m.outDegNat 3)) +
  (edgek m.e01 0 + edgek m.e02 (b2n (m.e01 && m.e12)) +
   edgek m.e03 (b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23)) +
   edgek m.e12 0 + edgek m.e13 (b2n (m.e12 && m.e23)) + edgek m.e23 0)

private def Mask4.key (m : Mask4) : ℕ × ℕ × ℕ × ℕ × ℕ :=
  (m.c2, m.c3, m.ivCount 0, m.ivCount 1, m.ivCount 2)

private def allMask4 (f : Mask4 → Bool) : Bool :=
  allBool fun a => allBool fun b => allBool fun c =>
  allBool fun d => allBool fun e => allBool fun g => f ⟨a, b, c, d, e, g⟩

private theorem allMask4_sound {f : Mask4 → Bool} (h : allMask4 f = true) (m : Mask4) :
    f m = true := by
  rcases m with ⟨e01, e02, e03, e12, e13, e23⟩
  exact allBool_sound (allBool_sound (allBool_sound (allBool_sound
    (allBool_sound (allBool_sound h e01) e02) e03) e12) e13) e23

private theorem Mask4.upper_rel (m : Mask4) {i j : Fin 4} (h : m.rel i j) : i < j := by
  fin_cases i <;> fin_cases j <;> simp [Mask4.rel, Mask4.edge] at h ⊢

private theorem Mask4.edges_eq (m : Mask4) :
    (Finset.univ.filter fun p : Fin 4 × Fin 4 => m.rel p.1 p.2).card = m.edges := by
  have hmem : ∀ p : Fin 4 × Fin 4, p.1 < p.2 →
      p ∈ ({(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)} : Finset (Fin 4 × Fin 4)) := by decide
  have hsub : (Finset.univ.filter fun p : Fin 4 × Fin 4 => m.rel p.1 p.2) =
      ({(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)} : Finset (Fin 4 × Fin 4)).filter
        fun p => m.rel p.1 p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
    exact fun h => hmem p (m.upper_rel h)
  rw [hsub, Finset.card_filter]
  simp [Mask4.edges, Mask4.rel, Mask4.edge, b2n]
  omega

private theorem Mask4.tri3_eq (m : Mask4) :
    (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 => m.rel t.1 t.2.1 ∧ m.rel t.2.1 t.2.2).card =
      m.tri3 := by
  have hsub : (Finset.univ.filter fun t : Fin 4 × Fin 4 × Fin 4 =>
      m.rel t.1 t.2.1 ∧ m.rel t.2.1 t.2.2) =
      ({(0,1,2), (0,1,3), (0,2,3), (1,2,3)} : Finset (Fin 4 × Fin 4 × Fin 4)).filter
        fun t => m.rel t.1 t.2.1 ∧ m.rel t.2.1 t.2.2 := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, iff_and_self]
    rintro ⟨hij, hjk⟩
    have h1 := m.upper_rel hij
    have h2 := m.upper_rel hjk
    fin_cases i <;> fin_cases j <;> fin_cases k <;> simp_all
  rw [hsub, Finset.card_filter]
  simp [Mask4.tri3, Mask4.rel, Mask4.edge, b2n]
  omega

private theorem Mask4.c2_eq (m : Mask4) : chainHistogram (addBoundsRel m.rel) 2 = m.c2 := by
  rw [chainHistogram_addBounds_two, m.edges_eq]
  rfl

private theorem Mask4.c3_eq (m : Mask4) : chainHistogram (addBoundsRel m.rel) 3 = m.c3 := by
  rw [chainHistogram_addBounds_three, m.tri3_eq, m.edges_eq]
  rfl

private theorem Mask4.inDeg_eq (m : Mask4) (j : Fin 4) : inDeg m.rel j = m.inDegNat j := by
  unfold inDeg
  rw [Finset.card_filter, Fin.sum_univ_four]
  fin_cases j <;> simp [Mask4.rel, Mask4.edge, Mask4.inDegNat, b2n]

private theorem Mask4.outDeg_eq (m : Mask4) (i : Fin 4) : outDeg m.rel i = m.outDegNat i := by
  unfold outDeg
  rw [Finset.card_filter, Fin.sum_univ_four]
  fin_cases i <;> simp [Mask4.rel, Mask4.edge, Mask4.outDegNat, b2n]

private theorem Mask4.ivCount_eq (m : Mask4) {k : ℕ} (hk : k < 4) :
    intervalAbundance (addBoundsRel m.rel) k = m.ivCount k := by
  rw [intervalAbundance_addBounds_lt m.rel hk]
  have h1 : (Finset.univ.filter fun j : Fin 4 => inDeg m.rel j = k).card =
      (if m.inDegNat 0 = k then 1 else 0) + (if m.inDegNat 1 = k then 1 else 0) +
      (if m.inDegNat 2 = k then 1 else 0) + (if m.inDegNat 3 = k then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp [m.inDeg_eq]
  have h2 : (Finset.univ.filter fun i : Fin 4 => outDeg m.rel i = k).card =
      (if m.outDegNat 0 = k then 1 else 0) + (if m.outDegNat 1 = k then 1 else 0) +
      (if m.outDegNat 2 = k then 1 else 0) + (if m.outDegNat 3 = k then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_four]
    simp [m.outDeg_eq]
  have h3 : intervalAbundance m.rel k =
      (if m.e01 && 0 == k then 1 else 0) +
      (if m.e02 && b2n (m.e01 && m.e12) == k then 1 else 0) +
      (if m.e03 && (b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23)) == k then 1 else 0) +
      (if m.e12 && 0 == k then 1 else 0) +
      (if m.e13 && b2n (m.e12 && m.e23) == k then 1 else 0) +
      (if m.e23 && 0 == k then 1 else 0) := by
    unfold intervalAbundance
    have hmem : ∀ p : Fin 4 × Fin 4, p.1 < p.2 →
        p ∈ ({(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)} : Finset (Fin 4 × Fin 4)) := by decide
    have hsub : (Finset.univ.filter fun p : Fin 4 × Fin 4 =>
        m.rel p.1 p.2 ∧ (intervalPoints m.rel p.1 p.2).card = k) =
        ({(0,1), (0,2), (0,3), (1,2), (1,3), (2,3)} : Finset (Fin 4 × Fin 4)).filter
          fun p => m.rel p.1 p.2 ∧ (intervalPoints m.rel p.1 p.2).card = k := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
      exact fun h => hmem p (m.upper_rel h.1)
    have hp01 : (intervalPoints m.rel 0 1).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_four]; simp [Mask4.rel, Mask4.edge]
    have hp02 : (intervalPoints m.rel 0 2).card = b2n (m.e01 && m.e12) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_four]
      simp [Mask4.rel, Mask4.edge, b2n]
    have hp03 : (intervalPoints m.rel 0 3).card = b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_four]
      simp [Mask4.rel, Mask4.edge, b2n]
    have hp12 : (intervalPoints m.rel 1 2).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_four]; simp [Mask4.rel, Mask4.edge]
    have hp13 : (intervalPoints m.rel 1 3).card = b2n (m.e12 && m.e23) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_four]
      simp [Mask4.rel, Mask4.edge, b2n]
    have hp23 : (intervalPoints m.rel 2 3).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_four]; simp [Mask4.rel, Mask4.edge]
    rw [hsub, Finset.card_filter]
    simp [Mask4.rel, Mask4.edge, hp01, hp02, hp03, hp12, hp13, hp23]
    omega
  rw [h1, h2, h3]
  rfl

private def Mask4.ofBits (n : ℕ) : Mask4 :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4, n.testBit 5⟩

private def rep4 : ℕ × ℕ × ℕ × ℕ × ℕ → Option Mask4
  | (9, 4, 8, 0, 0) => some (Mask4.ofBits 0)
  | (10, 6, 7, 2, 0) => some (Mask4.ofBits 1)
  | (11, 8, 6, 4, 0) => some (Mask4.ofBits 12)
  | (11, 8, 7, 2, 1) => some (Mask4.ofBits 3)
  | (12, 10, 7, 2, 2) => some (Mask4.ofBits 14)
  | (12, 10, 7, 3, 0) => some (Mask4.ofBits 7)
  | (12, 11, 6, 3, 2) => some (Mask4.ofBits 11)
  | (13, 12, 8, 0, 4) => some (Mask4.ofBits 30)
  | (13, 13, 6, 4, 1) => some (Mask4.ofBits 15)
  | (14, 16, 6, 3, 3) => some (Mask4.ofBits 31)
  | (14, 16, 6, 4, 1) => some (Mask4.ofBits 55)
  | (15, 20, 5, 4, 3) => some (Mask4.ofBits 63)
  | _ => none

private structure Perm4 where
  p0 : Fin 4
  p1 : Fin 4
  p2 : Fin 4
  p3 : Fin 4
  deriving DecidableEq

private def Perm4.apply (p : Perm4) : Fin 4 → Fin 4
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3

private def Perm4.isBij (p : Perm4) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p0 != p.p3 &&
  p.p1 != p.p2 && p.p1 != p.p3 && p.p2 != p.p3

private def all4 (f : Fin 4 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3

private theorem all4_sound {f : Fin 4 → Bool} (h : all4 f = true) (i : Fin 4) : f i = true := by
  simp only [all4, Bool.and_eq_true] at h
  fin_cases i <;> simp [h]

private def isIso4 (r1 r2 : Fin 4 → Fin 4 → Bool) (p : Perm4) : Bool :=
  p.isBij && all4 fun i => all4 fun j => r1 i j == r2 (p.apply i) (p.apply j)

private noncomputable def isIso4_sound {r1 r2 : Fin 4 → Fin 4 → Bool} {p : Perm4}
    (h : isIso4 r1 r2 p = true) :
    (fun i j => r1 i j = true) ≃r (fun i j => r2 i j = true) := by
  simp only [isIso4, Bool.and_eq_true] at h
  rcases h with ⟨hbij, hrel⟩
  simp only [Perm4.isBij, Bool.and_eq_true, bne_iff_ne] at hbij
  rcases hbij with ⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h12⟩, h13⟩, h23⟩
  have hinj : Function.Injective p.apply := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Perm4.apply] at hij ⊢
    all_goals first | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
      exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 |
      exact absurd hij.symm h01 | exact absurd hij.symm h02 | exact absurd hij.symm h03 |
      exact absurd hij.symm h12 | exact absurd hij.symm h13 | exact absurd hij.symm h23
  refine ⟨Equiv.ofBijective p.apply ⟨hinj, Finite.surjective_of_injective hinj⟩, @fun i j => ?_⟩
  have hij := all4_sound (all4_sound hrel i) j
  simp only [beq_iff_eq] at hij
  change r2 (p.apply i) (p.apply j) = true ↔ r1 i j = true
  rw [hij]

private def deg4 (r : Fin 4 → Fin 4 → Bool) (v : Fin 4) : ℕ × ℕ :=
  (b2n (r v 0) + b2n (r v 1) + b2n (r v 2) + b2n (r v 3),
   b2n (r 0 v) + b2n (r 1 v) + b2n (r 2 v) + b2n (r 3 v))

private def findIso4 (r1 r2 : Fin 4 → Fin 4 → Bool) : Option Perm4 :=
  let d10 := deg4 r1 0; let d11 := deg4 r1 1; let d12 := deg4 r1 2; let d13 := deg4 r1 3
  let d20 := deg4 r2 0; let d21 := deg4 r2 1; let d22 := deg4 r2 2; let d23 := deg4 r2 3
  let d2 (w : Fin 4) := match w.val with | 0 => d20 | 1 => d21 | 2 => d22 | _ => d23
  let fins : List (Fin 4) := [0, 1, 2, 3]
  fins.findSome? fun p0 =>
    if d10 != d2 p0 then none
    else fins.findSome? fun p1 =>
      if p1 == p0 || d11 != d2 p1 || r1 0 1 != r2 p0 p1 || r1 1 0 != r2 p1 p0 then none
      else fins.findSome? fun p2 =>
        if p2 == p0 || p2 == p1 || d12 != d2 p2 ||
           r1 0 2 != r2 p0 p2 || r1 2 0 != r2 p2 p0 ||
           r1 1 2 != r2 p1 p2 || r1 2 1 != r2 p2 p1 then none
        else fins.findSome? fun p3 =>
          if p3 == p0 || p3 == p1 || p3 == p2 || d13 != d2 p3 ||
             r1 0 3 != r2 p0 p3 || r1 3 0 != r2 p3 p0 ||
             r1 1 3 != r2 p1 p3 || r1 3 1 != r2 p3 p1 ||
             r1 2 3 != r2 p2 p3 || r1 3 2 != r2 p3 p2 then none
          else some ⟨p0, p1, p2, p3⟩

private def hasIso4 (r1 r2 : Fin 4 → Fin 4 → Bool) : Bool :=
  match findIso4 r1 r2 with
  | some p => isIso4 r1 r2 p
  | none => false

private theorem hasIso4_sound {r1 r2 : Fin 4 → Fin 4 → Bool} (h : hasIso4 r1 r2 = true) :
    Nonempty ((fun i j => r1 i j = true) ≃r (fun i j => r2 i j = true)) := by
  unfold hasIso4 at h
  cases hf : findIso4 r1 r2 with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    exact ⟨isIso4_sound h⟩

private def checkMask4 (m : Mask4) : Bool :=
  if !m.isTrans then true
  else
    match rep4 m.key with
    | none => false
    | some r => hasIso4 m.edge r.edge || hasIso4 m.edge (fun i j => r.edge j i)

private theorem checkMask4_all (m : Mask4) : checkMask4 m = true :=
  allMask4_sound (by rfl) m

theorem bounded_six_unique_isoOrDual (A B : BoundedCausalSet (Fin 6))
    [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k) :
    IsoOrDual A.before B.before := by
  classical
  obtain ⟨RA, hA, htA, ⟨eA⟩⟩ := A.exists_iso_addBounds (m := 4) (by simp)
  obtain ⟨RB, hB, htB, ⟨eB⟩⟩ := B.exists_iso_addBounds (m := 4) (by simp)
  let mA := Mask4.ofRel RA
  let mB := Mask4.ofRel RB
  have eRA : RA ≃r mA.rel := ⟨Equiv.refl _, @fun i j => Mask4.ofRel_rel hA i j⟩
  have eRB : RB ≃r mB.rel := ⟨Equiv.refl _, @fun i j => Mask4.ofRel_rel hB i j⟩
  have eA' : A.before ≃r addBoundsRel mA.rel := eA.trans (addBoundsRel_congr eRA)
  have eB' : B.before ≃r addBoundsRel mB.rel := eB.trans (addBoundsRel_congr eRB)
  have hc2 : mA.c2 = mB.c2 := by
    rw [← Mask4.c2_eq mA, ← Mask4.c2_eq mB, ← chainHistogram_congr eA' 2,
      ← chainHistogram_congr eB' 2, hch 2]
  have hc3 : mA.c3 = mB.c3 := by
    rw [← Mask4.c3_eq mA, ← Mask4.c3_eq mB, ← chainHistogram_congr eA' 3,
      ← chainHistogram_congr eB' 3, hch 3]
  have hi0 : mA.ivCount 0 = mB.ivCount 0 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 0, ← intervalAbundance_congr eB' 0, hiv 0]
  have hi1 : mA.ivCount 1 = mB.ivCount 1 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 1, ← intervalAbundance_congr eB' 1, hiv 1]
  have hi2 : mA.ivCount 2 = mB.ivCount 2 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 2, ← intervalAbundance_congr eB' 2, hiv 2]
  have hkey : mA.key = mB.key := by simp [Mask4.key, hc2, hc3, hi0, hi1, hi2]
  have htA' : mA.isTrans = true := Mask4.ofRel_isTrans htA
  have htB' : mB.isTrans = true := Mask4.ofRel_isTrans htB
  have hckA := checkMask4_all mA
  have hckB := checkMask4_all mB
  simp only [checkMask4, htA', htB', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hckA hckB
  rw [hkey] at hckA
  cases hrep : rep4 mB.key with
  | none => simp [hrep] at hckA
  | some r =>
    simp only [hrep, Bool.or_eq_true] at hckA hckB
    have hIsoA : IsoOrDual mA.rel r.rel := by
      rcases hckA with h | h
      · exact Or.inl (hasIso4_sound h)
      · exact Or.inr (hasIso4_sound h)
    have hIsoB : IsoOrDual mB.rel r.rel := by
      rcases hckB with h | h
      · exact Or.inl (hasIso4_sound h)
      · exact Or.inr (hasIso4_sound h)
    exact (IsoOrDual.trans (Or.inl ⟨eA'⟩)
      (addBoundsRel_isoOrDual (hIsoA.trans hIsoB.symm))).trans (Or.inl ⟨eB'.symm⟩)

/-- Unified theorem: for all `n <= 6`, `(chainHistogram, intervalAbundance)`
uniquely determines every bounded causal set on `Fin n` up to `IsoOrDual`. -/
theorem bounded_le_six_unique_isoOrDual {n : ℕ} (hn : n ≤ 6)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k) :
    IsoOrDual A.before B.before := by
  interval_cases n
  · exact Fin.elim0 A.bot
  · exact Or.inl (bounded_one_unique A B)
  · exact Or.inl (bounded_two_unique A B)
  · exact Or.inl (bounded_three_unique A B)
  · exact Or.inl (bounded_four_unique A B hch)
  · exact bounded_five_unique_isoOrDual A B hch
  · exact bounded_six_unique_isoOrDual A B hch hiv

/-! ### Case `n = 7` (`m = 5` interior events, 39 classes up to `IsoOrDual`, unique collision `{P7a, P7b}`) -/

private structure Mask5 where
  e01 : Bool
  e02 : Bool
  e03 : Bool
  e04 : Bool
  e12 : Bool
  e13 : Bool
  e14 : Bool
  e23 : Bool
  e24 : Bool
  e34 : Bool
  deriving DecidableEq

private def Mask5.edge (m : Mask5) (i j : Fin 5) : Bool :=
  match i.val, j.val with
  | 0, 1 => m.e01
  | 0, 2 => m.e02
  | 0, 3 => m.e03
  | 0, 4 => m.e04
  | 1, 2 => m.e12
  | 1, 3 => m.e13
  | 1, 4 => m.e14
  | 2, 3 => m.e23
  | 2, 4 => m.e24
  | 3, 4 => m.e34
  | _, _ => false

private def Mask5.rel (m : Mask5) (i j : Fin 5) : Prop := m.edge i j = true

private instance (m : Mask5) : DecidableRel m.rel :=
  fun i j => inferInstanceAs (Decidable (m.edge i j = true))

private def Mask5.isTrans (m : Mask5) : Bool :=
  (!(m.e01 && m.e12) || m.e02) &&
  (!(m.e01 && m.e13) || m.e03) &&
  (!(m.e01 && m.e14) || m.e04) &&
  (!(m.e02 && m.e23) || m.e03) &&
  (!(m.e02 && m.e24) || m.e04) &&
  (!(m.e03 && m.e34) || m.e04) &&
  (!(m.e12 && m.e23) || m.e13) &&
  (!(m.e12 && m.e24) || m.e14) &&
  (!(m.e13 && m.e34) || m.e14) &&
  (!(m.e23 && m.e34) || m.e24)

private def Mask5.ofRel (R : Fin 5 → Fin 5 → Prop) [DecidableRel R] : Mask5 :=
  ⟨decide (R 0 1), decide (R 0 2), decide (R 0 3), decide (R 0 4),
   decide (R 1 2), decide (R 1 3), decide (R 1 4),
   decide (R 2 3), decide (R 2 4), decide (R 3 4)⟩

private theorem Mask5.ofRel_rel {R : Fin 5 → Fin 5 → Prop} [DecidableRel R]
    (hup : ∀ i j, R i j → i < j) (i j : Fin 5) : (Mask5.ofRel R).rel i j ↔ R i j := by
  fin_cases i <;> fin_cases j <;> simp [Mask5.ofRel, Mask5.rel, Mask5.edge]
  all_goals intro h; exact absurd (hup _ _ h) (by decide)

private theorem Mask5.ofRel_isTrans {R : Fin 5 → Fin 5 → Prop} [DecidableRel R]
    (htrans : ∀ i j k, R i j → R j k → R i k) : (Mask5.ofRel R).isTrans = true := by
  unfold Mask5.isTrans Mask5.ofRel
  simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', Bool.and_eq_false_iff,
    decide_eq_false_iff_not, decide_eq_true_eq]
  refine ⟨⟨⟨⟨⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · by_cases h1 : R 0 1 <;> by_cases h2 : R 1 2 <;> simp [h1, h2]; exact htrans 0 1 2 h1 h2
  · by_cases h1 : R 0 1 <;> by_cases h2 : R 1 3 <;> simp [h1, h2]; exact htrans 0 1 3 h1 h2
  · by_cases h1 : R 0 1 <;> by_cases h2 : R 1 4 <;> simp [h1, h2]; exact htrans 0 1 4 h1 h2
  · by_cases h1 : R 0 2 <;> by_cases h2 : R 2 3 <;> simp [h1, h2]; exact htrans 0 2 3 h1 h2
  · by_cases h1 : R 0 2 <;> by_cases h2 : R 2 4 <;> simp [h1, h2]; exact htrans 0 2 4 h1 h2
  · by_cases h1 : R 0 3 <;> by_cases h2 : R 3 4 <;> simp [h1, h2]; exact htrans 0 3 4 h1 h2
  · by_cases h1 : R 1 2 <;> by_cases h2 : R 2 3 <;> simp [h1, h2]; exact htrans 1 2 3 h1 h2
  · by_cases h1 : R 1 2 <;> by_cases h2 : R 2 4 <;> simp [h1, h2]; exact htrans 1 2 4 h1 h2
  · by_cases h1 : R 1 3 <;> by_cases h2 : R 3 4 <;> simp [h1, h2]; exact htrans 1 3 4 h1 h2
  · by_cases h1 : R 2 3 <;> by_cases h2 : R 3 4 <;> simp [h1, h2]; exact htrans 2 3 4 h1 h2

private def Mask5.edges (m : Mask5) : ℕ :=
  b2n m.e01 + b2n m.e02 + b2n m.e03 + b2n m.e04 +
  b2n m.e12 + b2n m.e13 + b2n m.e14 +
  b2n m.e23 + b2n m.e24 + b2n m.e34

private def Mask5.tri3 (m : Mask5) : ℕ :=
  b2n (m.e01 && m.e12) + b2n (m.e01 && m.e13) + b2n (m.e01 && m.e14) +
  b2n (m.e02 && m.e23) + b2n (m.e02 && m.e24) + b2n (m.e03 && m.e34) +
  b2n (m.e12 && m.e23) + b2n (m.e12 && m.e24) + b2n (m.e13 && m.e34) +
  b2n (m.e23 && m.e34)

private def Mask5.c2 (m : Mask5) : ℕ := m.edges + 11
private def Mask5.c3 (m : Mask5) : ℕ := m.tri3 + 2 * m.edges + 5

private def Mask5.inDegNat (m : Mask5) : Fin 5 → ℕ
  | ⟨0, _⟩ => 0
  | ⟨1, _⟩ => b2n m.e01
  | ⟨2, _⟩ => b2n m.e02 + b2n m.e12
  | ⟨3, _⟩ => b2n m.e03 + b2n m.e13 + b2n m.e23
  | ⟨4, _⟩ => b2n m.e04 + b2n m.e14 + b2n m.e24 + b2n m.e34

private def Mask5.outDegNat (m : Mask5) : Fin 5 → ℕ
  | ⟨0, _⟩ => b2n m.e01 + b2n m.e02 + b2n m.e03 + b2n m.e04
  | ⟨1, _⟩ => b2n m.e12 + b2n m.e13 + b2n m.e14
  | ⟨2, _⟩ => b2n m.e23 + b2n m.e24
  | ⟨3, _⟩ => b2n m.e34
  | ⟨4, _⟩ => 0

private def Mask5.ivCount (m : Mask5) (k : ℕ) : ℕ :=
  let eqk (n : ℕ) : ℕ := if n = k then 1 else 0
  let edgek (b : Bool) (n : ℕ) : ℕ := if b && n == k then 1 else 0
  (eqk (m.inDegNat 0) + eqk (m.inDegNat 1) + eqk (m.inDegNat 2) +
   eqk (m.inDegNat 3) + eqk (m.inDegNat 4)) +
  (eqk (m.outDegNat 0) + eqk (m.outDegNat 1) + eqk (m.outDegNat 2) +
   eqk (m.outDegNat 3) + eqk (m.outDegNat 4)) +
  (edgek m.e01 0 +
   edgek m.e02 (b2n (m.e01 && m.e12)) +
   edgek m.e03 (b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23)) +
   edgek m.e04 (b2n (m.e01 && m.e14) + b2n (m.e02 && m.e24) + b2n (m.e03 && m.e34)) +
   edgek m.e12 0 +
   edgek m.e13 (b2n (m.e12 && m.e23)) +
   edgek m.e14 (b2n (m.e12 && m.e24) + b2n (m.e13 && m.e34)) +
   edgek m.e23 0 +
   edgek m.e24 (b2n (m.e23 && m.e34)) +
   edgek m.e34 0)

private def Mask5.key (m : Mask5) : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ :=
  (m.c2, m.c3, m.ivCount 0, m.ivCount 1, m.ivCount 2, m.ivCount 3)

private def allMask5 (f : Mask5 → Bool) : Bool :=
  allBool fun a => allBool fun b => allBool fun c => allBool fun d => allBool fun e =>
  allBool fun g => allBool fun h => allBool fun i => allBool fun j => allBool fun k =>
    f ⟨a, b, c, d, e, g, h, i, j, k⟩

private theorem allMask5_sound {f : Mask5 → Bool} (h : allMask5 f = true) (m : Mask5) :
    f m = true := by
  rcases m with ⟨e01, e02, e03, e04, e12, e13, e14, e23, e24, e34⟩
  exact allBool_sound (allBool_sound (allBool_sound (allBool_sound (allBool_sound
    (allBool_sound (allBool_sound (allBool_sound (allBool_sound
    (allBool_sound h e01) e02) e03) e04) e12) e13) e14) e23) e24) e34

private theorem Mask5.upper_rel (m : Mask5) {i j : Fin 5} (h : m.rel i j) : i < j := by
  fin_cases i <;> fin_cases j <;> simp [Mask5.rel, Mask5.edge] at h ⊢

private theorem Mask5.edges_eq (m : Mask5) :
    (Finset.univ.filter fun p : Fin 5 × Fin 5 => m.rel p.1 p.2).card = m.edges := by
  have hmem : ∀ p : Fin 5 × Fin 5, p.1 < p.2 →
      p ∈ ({(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} :
        Finset (Fin 5 × Fin 5)) := by decide
  have hsub : (Finset.univ.filter fun p : Fin 5 × Fin 5 => m.rel p.1 p.2) =
      ({(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} :
        Finset (Fin 5 × Fin 5)).filter fun p => m.rel p.1 p.2 := by
    ext p
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
    exact fun h => hmem p (m.upper_rel h)
  rw [hsub, Finset.card_filter]
  simp [Mask5.edges, Mask5.rel, Mask5.edge, b2n]
  omega

private theorem Mask5.tri3_eq (m : Mask5) :
    (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 => m.rel t.1 t.2.1 ∧ m.rel t.2.1 t.2.2).card =
      m.tri3 := by
  have hsub : (Finset.univ.filter fun t : Fin 5 × Fin 5 × Fin 5 =>
      m.rel t.1 t.2.1 ∧ m.rel t.2.1 t.2.2) =
      ({(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4),
        (1,2,3), (1,2,4), (1,3,4), (2,3,4)} : Finset (Fin 5 × Fin 5 × Fin 5)).filter
        fun t => m.rel t.1 t.2.1 ∧ m.rel t.2.1 t.2.2 := by
    ext ⟨i, j, k⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton, Prod.mk.injEq, iff_and_self]
    rintro ⟨hij, hjk⟩
    have h1 := m.upper_rel hij
    have h2 := m.upper_rel hjk
    have hmem : ∀ a b c : Fin 5, a < b → b < c →
        (a = 0 ∧ b = 1 ∧ c = 2) ∨ (a = 0 ∧ b = 1 ∧ c = 3) ∨ (a = 0 ∧ b = 1 ∧ c = 4) ∨
        (a = 0 ∧ b = 2 ∧ c = 3) ∨ (a = 0 ∧ b = 2 ∧ c = 4) ∨ (a = 0 ∧ b = 3 ∧ c = 4) ∨
        (a = 1 ∧ b = 2 ∧ c = 3) ∨ (a = 1 ∧ b = 2 ∧ c = 4) ∨ (a = 1 ∧ b = 3 ∧ c = 4) ∨
        (a = 2 ∧ b = 3 ∧ c = 4) := by decide
    exact hmem i j k h1 h2
  rw [hsub, Finset.card_filter]
  simp [Mask5.tri3, Mask5.rel, Mask5.edge, b2n]
  omega

private theorem Mask5.c2_eq (m : Mask5) : chainHistogram (addBoundsRel m.rel) 2 = m.c2 := by
  rw [chainHistogram_addBounds_two, m.edges_eq]
  rfl

private theorem Mask5.c3_eq (m : Mask5) : chainHistogram (addBoundsRel m.rel) 3 = m.c3 := by
  rw [chainHistogram_addBounds_three, m.tri3_eq, m.edges_eq]
  rfl

private theorem Mask5.inDeg_eq (m : Mask5) (j : Fin 5) : inDeg m.rel j = m.inDegNat j := by
  unfold inDeg
  rw [Finset.card_filter, Fin.sum_univ_five]
  fin_cases j <;> simp [Mask5.rel, Mask5.edge, Mask5.inDegNat, b2n]

private theorem Mask5.outDeg_eq (m : Mask5) (i : Fin 5) : outDeg m.rel i = m.outDegNat i := by
  unfold outDeg
  rw [Finset.card_filter, Fin.sum_univ_five]
  fin_cases i <;> simp [Mask5.rel, Mask5.edge, Mask5.outDegNat, b2n]

private theorem Mask5.ivCount_eq (m : Mask5) {k : ℕ} (hk : k < 5) :
    intervalAbundance (addBoundsRel m.rel) k = m.ivCount k := by
  rw [intervalAbundance_addBounds_lt m.rel hk]
  have h1 : (Finset.univ.filter fun j : Fin 5 => inDeg m.rel j = k).card =
      (if m.inDegNat 0 = k then 1 else 0) + (if m.inDegNat 1 = k then 1 else 0) +
      (if m.inDegNat 2 = k then 1 else 0) + (if m.inDegNat 3 = k then 1 else 0) +
      (if m.inDegNat 4 = k then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_five]
    simp [m.inDeg_eq]
  have h2 : (Finset.univ.filter fun i : Fin 5 => outDeg m.rel i = k).card =
      (if m.outDegNat 0 = k then 1 else 0) + (if m.outDegNat 1 = k then 1 else 0) +
      (if m.outDegNat 2 = k then 1 else 0) + (if m.outDegNat 3 = k then 1 else 0) +
      (if m.outDegNat 4 = k then 1 else 0) := by
    rw [Finset.card_filter, Fin.sum_univ_five]
    simp [m.outDeg_eq]
  have h3 : intervalAbundance m.rel k =
      (if m.e01 && 0 == k then 1 else 0) +
      (if m.e02 && b2n (m.e01 && m.e12) == k then 1 else 0) +
      (if m.e03 && (b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23)) == k then 1 else 0) +
      (if m.e04 && (b2n (m.e01 && m.e14) + b2n (m.e02 && m.e24) + b2n (m.e03 && m.e34)) == k then 1 else 0) +
      (if m.e12 && 0 == k then 1 else 0) +
      (if m.e13 && b2n (m.e12 && m.e23) == k then 1 else 0) +
      (if m.e14 && (b2n (m.e12 && m.e24) + b2n (m.e13 && m.e34)) == k then 1 else 0) +
      (if m.e23 && 0 == k then 1 else 0) +
      (if m.e24 && b2n (m.e23 && m.e34) == k then 1 else 0) +
      (if m.e34 && 0 == k then 1 else 0) := by
    unfold intervalAbundance
    have hmem : ∀ p : Fin 5 × Fin 5, p.1 < p.2 →
        p ∈ ({(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} :
          Finset (Fin 5 × Fin 5)) := by decide
    have hsub : (Finset.univ.filter fun p : Fin 5 × Fin 5 =>
        m.rel p.1 p.2 ∧ (intervalPoints m.rel p.1 p.2).card = k) =
        ({(0,1), (0,2), (0,3), (0,4), (1,2), (1,3), (1,4), (2,3), (2,4), (3,4)} :
          Finset (Fin 5 × Fin 5)).filter
          fun p => m.rel p.1 p.2 ∧ (intervalPoints m.rel p.1 p.2).card = k := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, iff_and_self]
      exact fun h => hmem p (m.upper_rel h.1)
    have hp01 : (intervalPoints m.rel 0 1).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge]
    have hp02 : (intervalPoints m.rel 0 2).card = b2n (m.e01 && m.e12) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge, b2n]
    have hp03 : (intervalPoints m.rel 0 3).card = b2n (m.e01 && m.e13) + b2n (m.e02 && m.e23) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge, b2n]
    have hp04 : (intervalPoints m.rel 0 4).card =
        b2n (m.e01 && m.e14) + b2n (m.e02 && m.e24) + b2n (m.e03 && m.e34) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge, b2n]
    have hp12 : (intervalPoints m.rel 1 2).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge]
    have hp13 : (intervalPoints m.rel 1 3).card = b2n (m.e12 && m.e23) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge, b2n]
    have hp14 : (intervalPoints m.rel 1 4).card = b2n (m.e12 && m.e24) + b2n (m.e13 && m.e34) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge, b2n]
    have hp23 : (intervalPoints m.rel 2 3).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge]
    have hp24 : (intervalPoints m.rel 2 4).card = b2n (m.e23 && m.e34) := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge, b2n]
    have hp34 : (intervalPoints m.rel 3 4).card = 0 := by
      unfold intervalPoints; rw [Finset.card_filter, Fin.sum_univ_five]; simp [Mask5.rel, Mask5.edge]
    rw [hsub, Finset.card_filter]
    simp [Mask5.rel, Mask5.edge, hp01, hp02, hp03, hp04, hp12, hp13, hp14, hp23, hp24, hp34]
    omega
  rw [h1, h2, h3]
  rfl

private def Mask5.ofBits (n : ℕ) : Mask5 :=
  ⟨n.testBit 0, n.testBit 1, n.testBit 2, n.testBit 3, n.testBit 4,
   n.testBit 5, n.testBit 6, n.testBit 7, n.testBit 8, n.testBit 9⟩

private inductive Rep5Outcome
  | none
  | one (r : Mask5)
  | pair7

private def p7aMask : Mask5 := Mask5.ofBits 127
private def p7bMask : Mask5 := Mask5.ofBits 431

private def addBoundsRel_p7aMask :
    addBoundsRel p7aMask.rel ≃r P7a.before := by
  refine ⟨Equiv.refl (Fin 7), @fun a b => ?_⟩
  revert a b
  decide

private def addBoundsRel_p7bMask :
    addBoundsRel p7bMask.rel ≃r P7b.before := by
  refine ⟨Equiv.refl (Fin 7), @fun a b => ?_⟩
  revert a b
  decide

private def rep5 : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ → Rep5Outcome
  | (11, 5, 10, 0, 0, 0) => .one (Mask5.ofBits 0)
  | (12, 7, 9, 2, 0, 0) => .one (Mask5.ofBits 1)
  | (13, 9, 8, 4, 0, 0) => .one (Mask5.ofBits 20)
  | (13, 9, 9, 2, 1, 0) => .one (Mask5.ofBits 3)
  | (14, 11, 8, 4, 1, 0) => .one (Mask5.ofBits 28)
  | (14, 11, 9, 2, 2, 0) => .one (Mask5.ofBits 22)
  | (14, 11, 9, 3, 0, 1) => .one (Mask5.ofBits 7)
  | (14, 12, 8, 3, 2, 0) => .one (Mask5.ofBits 19)
  | (15, 13, 9, 2, 3, 0) => .one (Mask5.ofBits 58)
  | (15, 13, 9, 3, 1, 1) => .one (Mask5.ofBits 30)
  | (15, 13, 9, 4, 0, 0) => .one (Mask5.ofBits 15)
  | (15, 13, 10, 0, 4, 0) => .one (Mask5.ofBits 54)
  | (15, 14, 7, 5, 2, 0) => .one (Mask5.ofBits 184)
  | (15, 14, 8, 4, 1, 1) => .one (Mask5.ofBits 23)
  | (16, 15, 10, 1, 3, 1) => .one (Mask5.ofBits 62)
  | (16, 16, 8, 4, 2, 1) => .one (Mask5.ofBits 188)
  | (16, 16, 8, 5, 0, 2) => .one (Mask5.ofBits 173)
  | (16, 16, 8, 5, 1, 0) => .one (Mask5.ofBits 31)
  | (16, 17, 8, 3, 3, 1) => .one (Mask5.ofBits 55)
  | (16, 17, 8, 4, 1, 2) => .one (Mask5.ofBits 167)
  | (17, 17, 11, 0, 3, 2) => .one (Mask5.ofBits 126)
  | (17, 18, 9, 3, 2, 2) => .one (Mask5.ofBits 238)
  | (17, 19, 7, 6, 2, 0) => .one (Mask5.ofBits 207)
  | (17, 19, 8, 4, 2, 2) => .one (Mask5.ofBits 190)
  | (17, 19, 8, 4, 3, 0) => .one (Mask5.ofBits 63)
  | (17, 19, 8, 5, 1, 1) => .one (Mask5.ofBits 175)
  | (17, 21, 7, 4, 3, 2) => .one (Mask5.ofBits 183)
  | (18, 21, 9, 3, 2, 3) => .one (Mask5.ofBits 254)
  | (18, 22, 8, 4, 3, 1) => .pair7
  | (18, 22, 8, 6, 0, 1) => .one (Mask5.ofBits 847)
  | (18, 23, 7, 5, 3, 1) => .one (Mask5.ofBits 191)
  | (19, 25, 8, 4, 2, 4) => .one (Mask5.ofBits 510)
  | (19, 25, 9, 2, 4, 2) => .one (Mask5.ofBits 495)
  | (19, 26, 7, 5, 3, 2) => .one (Mask5.ofBits 255)
  | (19, 26, 7, 6, 2, 1) => .one (Mask5.ofBits 863)
  | (20, 30, 7, 4, 4, 3) => .one (Mask5.ofBits 511)
  | (20, 30, 7, 5, 3, 2) => .one (Mask5.ofBits 895)
  | (21, 35, 6, 5, 4, 3) => .one (Mask5.ofBits 1023)
  | _ => .none

private structure Perm5 where
  p0 : Fin 5
  p1 : Fin 5
  p2 : Fin 5
  p3 : Fin 5
  p4 : Fin 5
  deriving DecidableEq

private def Perm5.apply (p : Perm5) : Fin 5 → Fin 5
  | ⟨0, _⟩ => p.p0
  | ⟨1, _⟩ => p.p1
  | ⟨2, _⟩ => p.p2
  | ⟨3, _⟩ => p.p3
  | ⟨4, _⟩ => p.p4

private def Perm5.isBij (p : Perm5) : Bool :=
  p.p0 != p.p1 && p.p0 != p.p2 && p.p0 != p.p3 && p.p0 != p.p4 &&
  p.p1 != p.p2 && p.p1 != p.p3 && p.p1 != p.p4 &&
  p.p2 != p.p3 && p.p2 != p.p4 && p.p3 != p.p4

private def all5 (f : Fin 5 → Bool) : Bool :=
  f 0 && f 1 && f 2 && f 3 && f 4

private theorem all5_sound {f : Fin 5 → Bool} (h : all5 f = true) (i : Fin 5) : f i = true := by
  simp only [all5, Bool.and_eq_true] at h
  fin_cases i <;> simp [h]

private def isIso5 (r1 r2 : Fin 5 → Fin 5 → Bool) (p : Perm5) : Bool :=
  p.isBij && all5 fun i => all5 fun j => r1 i j == r2 (p.apply i) (p.apply j)

private noncomputable def isIso5_sound {r1 r2 : Fin 5 → Fin 5 → Bool} {p : Perm5}
    (h : isIso5 r1 r2 p = true) :
    (fun i j => r1 i j = true) ≃r (fun i j => r2 i j = true) := by
  simp only [isIso5, Bool.and_eq_true] at h
  rcases h with ⟨hbij, hrel⟩
  simp only [Perm5.isBij, Bool.and_eq_true, bne_iff_ne] at hbij
  rcases hbij with ⟨⟨⟨⟨⟨⟨⟨⟨⟨h01, h02⟩, h03⟩, h04⟩, h12⟩, h13⟩, h14⟩, h23⟩, h24⟩, h34⟩
  have hinj : Function.Injective p.apply := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp [Perm5.apply] at hij ⊢
    all_goals first | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
      exact absurd hij h04 | exact absurd hij h12 | exact absurd hij h13 |
      exact absurd hij h14 | exact absurd hij h23 | exact absurd hij h24 |
      exact absurd hij h34 | exact absurd hij.symm h01 | exact absurd hij.symm h02 |
      exact absurd hij.symm h03 | exact absurd hij.symm h04 | exact absurd hij.symm h12 |
      exact absurd hij.symm h13 | exact absurd hij.symm h14 | exact absurd hij.symm h23 |
      exact absurd hij.symm h24 | exact absurd hij.symm h34
  refine ⟨Equiv.ofBijective p.apply ⟨hinj, Finite.surjective_of_injective hinj⟩, @fun i j => ?_⟩
  have hij := all5_sound (all5_sound hrel i) j
  simp only [beq_iff_eq] at hij
  change r2 (p.apply i) (p.apply j) = true ↔ r1 i j = true
  rw [hij]

private def deg5 (r : Fin 5 → Fin 5 → Bool) (v : Fin 5) : ℕ × ℕ :=
  (b2n (r v 0) + b2n (r v 1) + b2n (r v 2) + b2n (r v 3) + b2n (r v 4),
   b2n (r 0 v) + b2n (r 1 v) + b2n (r 2 v) + b2n (r 3 v) + b2n (r 4 v))

private def findIso5 (r1 r2 : Fin 5 → Fin 5 → Bool) : Option Perm5 :=
  let d10 := deg5 r1 0; let d11 := deg5 r1 1; let d12 := deg5 r1 2
  let d13 := deg5 r1 3; let d14 := deg5 r1 4
  let d20 := deg5 r2 0; let d21 := deg5 r2 1; let d22 := deg5 r2 2
  let d23 := deg5 r2 3; let d24 := deg5 r2 4
  let d2 (w : Fin 5) :=
    match w.val with | 0 => d20 | 1 => d21 | 2 => d22 | 3 => d23 | _ => d24
  let fins : List (Fin 5) := [0, 1, 2, 3, 4]
  fins.findSome? fun p0 =>
    if d10 != d2 p0 then none
    else fins.findSome? fun p1 =>
      if p1 == p0 || d11 != d2 p1 || r1 0 1 != r2 p0 p1 || r1 1 0 != r2 p1 p0 then none
      else fins.findSome? fun p2 =>
        if p2 == p0 || p2 == p1 || d12 != d2 p2 ||
           r1 0 2 != r2 p0 p2 || r1 2 0 != r2 p2 p0 ||
           r1 1 2 != r2 p1 p2 || r1 2 1 != r2 p2 p1 then none
        else fins.findSome? fun p3 =>
          if p3 == p0 || p3 == p1 || p3 == p2 || d13 != d2 p3 ||
             r1 0 3 != r2 p0 p3 || r1 3 0 != r2 p3 p0 ||
             r1 1 3 != r2 p1 p3 || r1 3 1 != r2 p3 p1 ||
             r1 2 3 != r2 p2 p3 || r1 3 2 != r2 p3 p2 then none
          else fins.findSome? fun p4 =>
            if p4 == p0 || p4 == p1 || p4 == p2 || p4 == p3 || d14 != d2 p4 ||
               r1 0 4 != r2 p0 p4 || r1 4 0 != r2 p4 p0 ||
               r1 1 4 != r2 p1 p4 || r1 4 1 != r2 p4 p1 ||
               r1 2 4 != r2 p2 p4 || r1 4 2 != r2 p4 p2 ||
               r1 3 4 != r2 p3 p4 || r1 4 3 != r2 p4 p3 then none
            else some ⟨p0, p1, p2, p3, p4⟩

private def hasIso5 (r1 r2 : Fin 5 → Fin 5 → Bool) : Bool :=
  match findIso5 r1 r2 with
  | some p => isIso5 r1 r2 p
  | none => false

private theorem hasIso5_sound {r1 r2 : Fin 5 → Fin 5 → Bool} (h : hasIso5 r1 r2 = true) :
    Nonempty ((fun i j => r1 i j = true) ≃r (fun i j => r2 i j = true)) := by
  unfold hasIso5 at h
  cases hf : findIso5 r1 r2 with
  | none => simp [hf] at h
  | some p =>
    simp [hf] at h
    exact ⟨isIso5_sound h⟩

private def hasIsoOrDual5 (m r : Mask5) : Bool :=
  hasIso5 m.edge r.edge || hasIso5 m.edge (fun i j => r.edge j i)

private theorem hasIsoOrDual5_sound {m r : Mask5} (h : hasIsoOrDual5 m r = true) :
    IsoOrDual m.rel r.rel := by
  simp only [hasIsoOrDual5, Bool.or_eq_true] at h
  rcases h with h1 | h2
  · exact Or.inl (hasIso5_sound h1)
  · exact Or.inr (hasIso5_sound h2)

private def checkMask5 (m : Mask5) : Bool :=
  if !m.isTrans then true
  else
    match rep5 m.key with
    | .none => false
    | .one r => hasIsoOrDual5 m r
    | .pair7 => hasIsoOrDual5 m p7aMask || hasIsoOrDual5 m p7bMask

private theorem checkMask5_all (m : Mask5) : checkMask5 m = true :=
  allMask5_sound (by rfl) m

/-- Exact classification at `n = 7`: any two bounded causal sets on `Fin 7`
with identical `chainHistogram` and `intervalAbundance` are either `IsoOrDual`
or equivalent (up to `IsoOrDual`) to the unique colliding pair `{P7a, P7b}`. -/
theorem bounded_seven_unique_collision (A B : BoundedCausalSet (Fin 7))
    [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k) :
    IsoOrDual A.before B.before ∨
    (IsoOrDual A.before P7a.before ∧ IsoOrDual B.before P7b.before) ∨
    (IsoOrDual A.before P7b.before ∧ IsoOrDual B.before P7a.before) := by
  classical
  obtain ⟨RA, hA, htA, ⟨eA⟩⟩ := A.exists_iso_addBounds (m := 5) (by simp)
  obtain ⟨RB, hB, htB, ⟨eB⟩⟩ := B.exists_iso_addBounds (m := 5) (by simp)
  let mA := Mask5.ofRel RA
  let mB := Mask5.ofRel RB
  have eRA : RA ≃r mA.rel := ⟨Equiv.refl _, @fun i j => Mask5.ofRel_rel hA i j⟩
  have eRB : RB ≃r mB.rel := ⟨Equiv.refl _, @fun i j => Mask5.ofRel_rel hB i j⟩
  have eA' : A.before ≃r addBoundsRel mA.rel := eA.trans (addBoundsRel_congr eRA)
  have eB' : B.before ≃r addBoundsRel mB.rel := eB.trans (addBoundsRel_congr eRB)
  have hc2 : mA.c2 = mB.c2 := by
    rw [← Mask5.c2_eq mA, ← Mask5.c2_eq mB, ← chainHistogram_congr eA' 2,
      ← chainHistogram_congr eB' 2, hch 2]
  have hc3 : mA.c3 = mB.c3 := by
    rw [← Mask5.c3_eq mA, ← Mask5.c3_eq mB, ← chainHistogram_congr eA' 3,
      ← chainHistogram_congr eB' 3, hch 3]
  have hi0 : mA.ivCount 0 = mB.ivCount 0 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 0, ← intervalAbundance_congr eB' 0, hiv 0]
  have hi1 : mA.ivCount 1 = mB.ivCount 1 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 1, ← intervalAbundance_congr eB' 1, hiv 1]
  have hi2 : mA.ivCount 2 = mB.ivCount 2 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 2, ← intervalAbundance_congr eB' 2, hiv 2]
  have hi3 : mA.ivCount 3 = mB.ivCount 3 := by
    rw [← mA.ivCount_eq (by decide), ← mB.ivCount_eq (by decide),
      ← intervalAbundance_congr eA' 3, ← intervalAbundance_congr eB' 3, hiv 3]
  have hkey : mA.key = mB.key := by simp [Mask5.key, hc2, hc3, hi0, hi1, hi2, hi3]
  have htA' : mA.isTrans = true := Mask5.ofRel_isTrans htA
  have htB' : mB.isTrans = true := Mask5.ofRel_isTrans htB
  have hckA := checkMask5_all mA
  have hckB := checkMask5_all mB
  simp only [checkMask5, htA', htB', Bool.not_true, Bool.false_eq_true, ↓reduceIte] at hckA hckB
  rw [hkey] at hckA
  cases hrep : rep5 mB.key with
  | none => simp [hrep] at hckA
  | one r =>
    simp only [hrep] at hckA hckB
    have hIsoA := hasIsoOrDual5_sound hckA
    have hIsoB := hasIsoOrDual5_sound hckB
    left
    exact (IsoOrDual.trans (Or.inl ⟨eA'⟩)
      (addBoundsRel_isoOrDual (hIsoA.trans hIsoB.symm))).trans (Or.inl ⟨eB'.symm⟩)
  | pair7 =>
    simp only [hrep, Bool.or_eq_true] at hckA hckB
    have hA_cases : IsoOrDual A.before P7a.before ∨ IsoOrDual A.before P7b.before := by
      rcases hckA with h1 | h2
      · left
        exact (IsoOrDual.trans (Or.inl ⟨eA'⟩) (addBoundsRel_isoOrDual (hasIsoOrDual5_sound h1))).trans
          (Or.inl ⟨addBoundsRel_p7aMask⟩)
      · right
        exact (IsoOrDual.trans (Or.inl ⟨eA'⟩) (addBoundsRel_isoOrDual (hasIsoOrDual5_sound h2))).trans
          (Or.inl ⟨addBoundsRel_p7bMask⟩)
    have hB_cases : IsoOrDual B.before P7a.before ∨ IsoOrDual B.before P7b.before := by
      rcases hckB with h1 | h2
      · left
        exact (IsoOrDual.trans (Or.inl ⟨eB'⟩) (addBoundsRel_isoOrDual (hasIsoOrDual5_sound h1))).trans
          (Or.inl ⟨addBoundsRel_p7aMask⟩)
      · right
        exact (IsoOrDual.trans (Or.inl ⟨eB'⟩) (addBoundsRel_isoOrDual (hasIsoOrDual5_sound h2))).trans
          (Or.inl ⟨addBoundsRel_p7bMask⟩)
    rcases hA_cases with hAa | hAb <;> rcases hB_cases with hBa | hBb
    · exact Or.inl (hAa.trans hBa.symm)
    · exact Or.inr (Or.inl ⟨hAa, hBb⟩)
    · exact Or.inr (Or.inr ⟨hAb, hBa⟩)
    · exact Or.inl (hAb.trans hBb.symm)

/-! ### Corollaries at `n <= 7`: restoring uniqueness via antichains, degrees, or 3-event subposets -/

private theorem antichain_eq_of_isoOrDual {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (h : IsoOrDual r s) (k : ℕ) : antichainHistogram r k = antichainHistogram s k := by
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact antichainHistogram_congr e k
  · obtain ⟨e⟩ := h
    exact (antichainHistogram_congr e k).trans (antichainHistogram_flip s k)

private theorem degProfile_eq_or_dual_of_isoOrDual {α β : Type*} [Fintype α] [Fintype β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (h : IsoOrDual r s) :
    degreeProfile r = degreeProfile s ∨ degreeProfile r = dualDegreeProfile (degreeProfile s) := by
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact Or.inl (degreeProfile_congr e)
  · obtain ⟨e⟩ := h
    exact Or.inr ((degreeProfile_congr e).trans (degreeProfile_flip s))

private theorem dualDegreeProfile_involutive (m : Multiset (ℕ × ℕ)) :
    dualDegreeProfile (dualDegreeProfile m) = m := by
  unfold dualDegreeProfile
  rw [Multiset.map_map]
  simp

private theorem subposet3_antichain_eq_of_isoOrDual {α β : Type*} [Fintype α] [DecidableEq α]
    [Fintype β] [DecidableEq β]
    {r : α → α → Prop} {s : β → β → Prop} [DecidableRel r] [DecidableRel s]
    (h : IsoOrDual r s) :
    subposet3Count r .antichain3 = subposet3Count s .antichain3 := by
  rcases h with h | h
  · obtain ⟨e⟩ := h
    exact subposet3Count_congr e .antichain3
  · obtain ⟨e⟩ := h
    exact (subposet3Count_congr e .antichain3).trans (subposet3Count_flip s .antichain3)

theorem bounded_le_seven_unique_with_antichains {n : ℕ} (hn : n ≤ 7)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k)
    (hanti : ∀ k, antichainHistogram A.before k = antichainHistogram B.before k) :
    IsoOrDual A.before B.before := by
  by_cases h6 : n ≤ 6
  · exact bounded_le_six_unique_isoOrDual h6 A B hch hiv
  · have h7 : n = 7 := by omega
    subst h7
    have hp1 := P7_separated_by_antichains.1
    have hp2 := P7_separated_by_antichains.2
    rcases bounded_seven_unique_collision A B hch hiv with h | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact h
    · exfalso
      have h1 := antichain_eq_of_isoOrDual hA 3
      have h2 := antichain_eq_of_isoOrDual hB 3
      have h3 := hanti 3
      omega
    · exfalso
      have h1 := antichain_eq_of_isoOrDual hA 3
      have h2 := antichain_eq_of_isoOrDual hB 3
      have h3 := hanti 3
      omega

theorem bounded_le_seven_unique_with_subposet3 {n : ℕ} (hn : n ≤ 7)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k)
    (hsub : ∀ t : Subposet3, subposet3Count A.before t = subposet3Count B.before t) :
    IsoOrDual A.before B.before := by
  by_cases h6 : n ≤ 6
  · exact bounded_le_six_unique_isoOrDual h6 A B hch hiv
  · have h7 : n = 7 := by omega
    subst h7
    have hp1 := P7_separated_by_subposet3.1
    have hp2 := P7_separated_by_subposet3.2.1
    rcases bounded_seven_unique_collision A B hch hiv with h | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact h
    · exfalso
      have h1 := subposet3_antichain_eq_of_isoOrDual hA
      have h2 := subposet3_antichain_eq_of_isoOrDual hB
      have h3 := hsub .antichain3
      omega
    · exfalso
      have h1 := subposet3_antichain_eq_of_isoOrDual hA
      have h2 := subposet3_antichain_eq_of_isoOrDual hB
      have h3 := hsub .antichain3
      omega

theorem bounded_le_seven_unique_with_degreeProfile_isoOrDual {n : ℕ} (hn : n ≤ 7)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k)
    (hdeg : degreeProfile A.before = degreeProfile B.before ∨
            degreeProfile A.before = dualDegreeProfile (degreeProfile B.before)) :
    IsoOrDual A.before B.before := by
  by_cases h6 : n ≤ 6
  · exact bounded_le_six_unique_isoOrDual h6 A B hch hiv
  · have h7 : n = 7 := by omega
    subst h7
    rcases bounded_seven_unique_collision A B hch hiv with h | ⟨hA, hB⟩ | ⟨hA, hB⟩
    · exact h
    · exfalso
      rcases degProfile_eq_or_dual_of_isoOrDual hA with hda | hda <;>
        rcases degProfile_eq_or_dual_of_isoOrDual hB with hdb | hdb <;>
        rcases hdeg with hd | hd
      · exact P7_separated_by_degreeProfile.1 (hda.symm.trans (hd.trans hdb))
      · exact P7_separated_by_degreeProfile.2
          (hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb)))
      · exact P7_separated_by_degreeProfile.2 (hda.symm.trans (hd.trans hdb))
      · have := hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb))
        rw [dualDegreeProfile_involutive] at this
        exact P7_separated_by_degreeProfile.1 this
      · have h' := congrArg dualDegreeProfile (hda.symm.trans (hd.trans hdb))
        rw [dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.2 h'
      · have h' := congrArg dualDegreeProfile
          (hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb)))
        rw [dualDegreeProfile_involutive, dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.1 h'
      · have h' := congrArg dualDegreeProfile (hda.symm.trans (hd.trans hdb))
        rw [dualDegreeProfile_involutive, dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.1 h'
      · have h' := congrArg dualDegreeProfile
          (hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb)))
        rw [dualDegreeProfile_involutive, dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.2 h'
    · exfalso
      rcases degProfile_eq_or_dual_of_isoOrDual hA with hda | hda <;>
        rcases degProfile_eq_or_dual_of_isoOrDual hB with hdb | hdb <;>
        rcases hdeg with hd | hd
      · exact P7_separated_by_degreeProfile.1 (hdb.symm.trans (hd.symm.trans hda))
      · have h' := congrArg dualDegreeProfile (hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb)))
        rw [dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.2 h'.symm
      · have h' := hda.symm.trans (hd.trans hdb)
        have h'' := congrArg dualDegreeProfile h'
        rw [dualDegreeProfile_involutive] at h''
        exact P7_separated_by_degreeProfile.2 h''.symm
      · have h' := hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb))
        rw [dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.1 h'.symm
      · exact P7_separated_by_degreeProfile.2 (hdb.symm.trans (hd.symm.trans hda))
      · have h' := hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb))
        have h'' := congrArg dualDegreeProfile h'
        rw [dualDegreeProfile_involutive, dualDegreeProfile_involutive] at h''
        exact P7_separated_by_degreeProfile.1 h''.symm
      · have h' := congrArg dualDegreeProfile (hda.symm.trans (hd.trans hdb))
        rw [dualDegreeProfile_involutive, dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.1 h'.symm
      · have h' := hda.symm.trans (hd.trans (congrArg dualDegreeProfile hdb))
        rw [dualDegreeProfile_involutive] at h'
        exact P7_separated_by_degreeProfile.2 h'.symm

/-! ### Strengthening at `n <= 7`: strict isomorphism (no time-reversal ambiguity) with `degreeProfile` -/

private def selfDualDegCheck3 (m : Mask3) : Bool :=
  let ds : List (ℕ × ℕ) :=
    [(b2n m.e01 + b2n m.e02, 0), (b2n m.e12, b2n m.e01), (0, b2n m.e02 + b2n m.e12)]
  let dds := ds.map Prod.swap
  if ds.all (fun p => ds.count p == dds.count p) then
    hasIso3 m.edge (fun i j => m.edge j i)
  else true

private def selfDualDegCheck4 (m : Mask4) : Bool :=
  let ds : List (ℕ × ℕ) :=
    [(m.outDegNat 0, m.inDegNat 0), (m.outDegNat 1, m.inDegNat 1),
     (m.outDegNat 2, m.inDegNat 2), (m.outDegNat 3, m.inDegNat 3)]
  let dds := ds.map Prod.swap
  if ds.all (fun p => ds.count p == dds.count p) then
    hasIso4 m.edge (fun i j => m.edge j i)
  else true

private def selfDualDegCheck5 (m : Mask5) : Bool :=
  let ds : List (ℕ × ℕ) :=
    [(m.outDegNat 0, m.inDegNat 0), (m.outDegNat 1, m.inDegNat 1),
     (m.outDegNat 2, m.inDegNat 2), (m.outDegNat 3, m.inDegNat 3),
     (m.outDegNat 4, m.inDegNat 4)]
  let dds := ds.map Prod.swap
  if ds.all (fun p => ds.count p == dds.count p) then
    hasIso5 m.edge (fun i j => m.edge j i)
  else true

private theorem selfDualDegCheck3_all (m : Mask3) :
    (!m.isTrans || selfDualDegCheck3 m) = true := by
  cases m; rename_i a b c; cases a <;> cases b <;> cases c <;> rfl

private theorem selfDualDegCheck4_all (m : Mask4) :
    (!m.isTrans || selfDualDegCheck4 m) = true :=
  allMask4_sound (f := fun x => !x.isTrans || selfDualDegCheck4 x) (by rfl) m

private theorem selfDualDegCheck5_all (m : Mask5) :
    (!m.isTrans || selfDualDegCheck5 m) = true :=
  allMask5_sound (f := fun x => !x.isTrans || selfDualDegCheck5 x) (by rfl) m

private theorem outDeg_addBounds_embInt {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (i : Fin m) : outDeg (addBoundsRel R) (embInt i) = outDeg R i + 1 := by
  unfold outDeg
  have h : (Finset.univ.filter fun y : Fin (m + 2) => addBoundsRel R (embInt i) y) =
      insert ⟨m + 1, by omega⟩ ((Finset.univ.filter fun j : Fin m => R i j).image embInt) := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hy
      have hy0 := addBoundsRel_snd_pos hy
      by_cases hym : y.val = m + 1
      · exact Or.inl (Fin.ext hym)
      · let iy : Fin m := ⟨y.val - 1, by omega⟩
        have hye : embInt iy = y := Fin.ext (by dsimp [embInt, iy]; omega)
        exact Or.inr ⟨iy, (addBoundsRel_embInt R i iy).mp (by rwa [hye]), hye⟩
    · rintro (rfl | ⟨j, hij, rfl⟩)
      · exact (addBoundsRel_top_iff R (embInt i)).mpr (by dsimp [embInt]; omega)
      · exact (addBoundsRel_embInt R i j).mpr hij
  have hnotmem : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉
      (Finset.univ.filter fun j : Fin m => R i j).image embInt := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨j, _, hj⟩
    have := congrArg Fin.val hj
    dsimp [embInt] at this; omega
  rw [h, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ embInt_inj]

private theorem inDeg_addBounds_embInt {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R]
    (j : Fin m) : inDeg (addBoundsRel R) (embInt j) = inDeg R j + 1 := by
  unfold inDeg
  have h : (Finset.univ.filter fun x : Fin (m + 2) => addBoundsRel R x (embInt j)) =
      insert 0 ((Finset.univ.filter fun i : Fin m => R i j).image embInt) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_image]
    constructor
    · intro hx
      have hxm := addBoundsRel_fst_lt_top hx
      by_cases hx0 : x.val = 0
      · exact Or.inl (Fin.ext hx0)
      · let ix : Fin m := ⟨x.val - 1, by omega⟩
        have hxe : embInt ix = x := Fin.ext (by dsimp [embInt, ix]; omega)
        exact Or.inr ⟨ix, (addBoundsRel_embInt R ix j).mp (by rwa [hxe]), hxe⟩
    · rintro (rfl | ⟨i, hij, rfl⟩)
      · exact (addBoundsRel_zero_iff R (embInt j)).mpr (by dsimp [embInt]; omega)
      · exact (addBoundsRel_embInt R i j).mpr hij
  have hnotmem : (0 : Fin (m + 2)) ∉
      (Finset.univ.filter fun i : Fin m => R i j).image embInt := by
    intro hm
    rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have := congrArg Fin.val hi
    dsimp [embInt] at this; omega
  rw [h, Finset.card_insert_of_notMem hnotmem, Finset.card_image_of_injective _ embInt_inj]

private theorem outDeg_addBounds_zero {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    outDeg (addBoundsRel R) 0 = m + 1 := by
  unfold outDeg
  have h : (Finset.univ.filter fun y : Fin (m + 2) => addBoundsRel R 0 y) =
      (Finset.univ : Finset (Fin (m + 2))).erase 0 := by
    ext y
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      addBoundsRel_zero_iff]
    exact ⟨fun hy => Fin.ne_of_gt (by simpa using hy), fun hy => Nat.pos_of_ne_zero (fun h0 => hy (Fin.ext h0))⟩
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, Fintype.card_fin]
  omega

private theorem inDeg_addBounds_zero {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    inDeg (addBoundsRel R) 0 = 0 := by
  unfold inDeg
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun x _ h => by
    have := addBoundsRel_snd_pos h; simp at this)

private theorem outDeg_addBounds_top {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    outDeg (addBoundsRel R) ⟨m + 1, by omega⟩ = 0 := by
  unfold outDeg
  exact Finset.card_eq_zero.mpr (Finset.filter_eq_empty_iff.mpr fun y _ h => by
    have := addBoundsRel_fst_lt_top h; simp at this)

private theorem inDeg_addBounds_top {m : ℕ} (R : Fin m → Fin m → Prop) [DecidableRel R] :
    inDeg (addBoundsRel R) ⟨m + 1, by omega⟩ = m + 1 := by
  unfold inDeg
  have h : (Finset.univ.filter fun x : Fin (m + 2) => addBoundsRel R x ⟨m + 1, by omega⟩) =
      (Finset.univ : Finset (Fin (m + 2))).erase ⟨m + 1, by omega⟩ := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase, and_true,
      addBoundsRel_top_iff]
    exact ⟨fun hx heq => by subst heq; dsimp at hx; omega,
      fun hx => Nat.lt_of_le_of_ne (by omega) (fun h => hx (Fin.ext h))⟩
  rw [h, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
  omega

private theorem degreeProfile_addBounds_selfDual_imp_int {m : ℕ}
    (R : Fin m → Fin m → Prop) [DecidableRel R]
    (h : degreeProfile (addBoundsRel R) = dualDegreeProfile (degreeProfile (addBoundsRel R))) :
    degreeProfile R = dualDegreeProfile (degreeProfile R) := by
  -- Both `0` and `m+1` contribute `(m+1, 0)` and `(0, m+1)`, which swap to each other;
  -- interior vertices contribute `(outDeg R i + 1, inDeg R i + 1)`.
  have huniv : (Finset.univ : Finset (Fin (m + 2))) =
      insert 0 (insert ⟨m + 1, by omega⟩ ((Finset.univ : Finset (Fin m)).image embInt)) := by
    ext x
    simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_image, true_and, true_iff]
    by_cases h0 : x.val = 0
    · exact Or.inl (Fin.ext h0)
    · by_cases hm : x.val = m + 1
      · exact Or.inr (Or.inl (Fin.ext hm))
      · exact Or.inr (Or.inr ⟨⟨x.val - 1, by omega⟩, Fin.ext (by dsimp [embInt]; omega)⟩)
  have hm1 : (⟨m + 1, by omega⟩ : Fin (m + 2)) ∉ (Finset.univ : Finset (Fin m)).image embInt := by
    intro hm; rcases Finset.mem_image.mp hm with ⟨i, _, hi⟩
    have := congrArg Fin.val hi; dsimp [embInt] at this; omega
  have hm0 : (0 : Fin (m + 2)) ∉
      insert ⟨m + 1, by omega⟩ ((Finset.univ : Finset (Fin m)).image embInt) := by
    intro hm
    rcases Finset.mem_insert.mp hm with h0 | hi
    · have := congrArg Fin.val h0; dsimp at this; omega
    · rcases Finset.mem_image.mp hi with ⟨i, _, hi'⟩
      have := congrArg Fin.val hi'; dsimp [embInt] at this; omega
  have hval : (Finset.univ : Finset (Fin (m + 2))).val =
      (0 : Fin (m + 2)) ::ₘ (⟨m + 1, by omega⟩ : Fin (m + 2)) ::ₘ
      ((Finset.univ : Finset (Fin m)).val.map embInt) := by
    rw [huniv, Finset.insert_val_of_notMem hm0, Finset.insert_val_of_notMem hm1]
    have himg : ((Finset.univ : Finset (Fin m)).image embInt).val =
        (Finset.univ : Finset (Fin m)).val.map embInt := by
      have : (Finset.univ : Finset (Fin m)).image embInt =
          (Finset.univ : Finset (Fin m)).map ⟨embInt, embInt_inj⟩ := by
        ext x; simp
      rw [this]; rfl
    rw [himg]
  let shift : ℕ × ℕ → ℕ × ℕ := fun p => (p.1 + 1, p.2 + 1)
  have hshift_inj : Function.Injective shift := by
    intro a b hab
    have := Prod.mk.inj hab
    exact Prod.ext (by omega) (by omega)
  have hdp : degreeProfile (addBoundsRel R) =
      (m + 1, 0) ::ₘ (0, m + 1) ::ₘ (degreeProfile R).map shift := by
    unfold degreeProfile
    rw [hval, Multiset.map_cons, Multiset.map_cons, Multiset.map_map, Multiset.map_map]
    rw [outDeg_addBounds_zero, inDeg_addBounds_zero, outDeg_addBounds_top, inDeg_addBounds_top]
    congr 2
    refine Multiset.map_congr rfl fun i _ => ?_
    exact Prod.ext (outDeg_addBounds_embInt R i) (inDeg_addBounds_embInt R i)
  have hddp : dualDegreeProfile (degreeProfile (addBoundsRel R)) =
      (0, m + 1) ::ₘ (m + 1, 0) ::ₘ (dualDegreeProfile (degreeProfile R)).map shift := by
    unfold dualDegreeProfile
    rw [hdp, Multiset.map_cons, Multiset.map_cons, Multiset.map_map, Multiset.map_map]
    rfl
  rw [hddp, hdp] at h
  have hswap : (0, m + 1) ::ₘ (m + 1, 0) ::ₘ (dualDegreeProfile (degreeProfile R)).map shift =
      (m + 1, 0) ::ₘ (0, m + 1) ::ₘ (dualDegreeProfile (degreeProfile R)).map shift :=
    Multiset.cons_swap _ _ _
  rw [hswap] at h
  have hmap : (degreeProfile R).map shift = (dualDegreeProfile (degreeProfile R)).map shift :=
    (Multiset.cons_inj_right _).mp ((Multiset.cons_inj_right _).mp h)
  exact Multiset.map_injective hshift_inj hmap

private theorem multiset_eq_of_list_count_eq {l : List (ℕ × ℕ)}
    (h : (l : Multiset (ℕ × ℕ)) = ((l.map Prod.swap) : Multiset (ℕ × ℕ))) :
    l.all (fun p => l.count p == (l.map Prod.swap).count p) = true := by
  rw [List.all_eq_true]
  intro p _
  rw [beq_iff_eq]
  have hc := congrArg (fun m : Multiset (ℕ × ℕ) => Multiset.count p m) h
  simpa only [Multiset.coe_count] using hc

private theorem selfDual_of_selfDual_deg_le7 {n : ℕ} (hn : n ≤ 7)
    (A : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    (hdeg : degreeProfile A.before = dualDegreeProfile (degreeProfile A.before)) :
    Nonempty (A.before ≃r flipRel A.before) := by
  classical
  interval_cases n
  · exact Fin.elim0 A.bot
  · refine ⟨{ toEquiv := Equiv.refl (Fin 1), map_rel_iff' := @fun a b => ?_ }⟩
    have ha : a = b := Subsingleton.elim a b
    subst ha
    exact ⟨fun h => False.elim (A.irrefl a h), fun h => False.elim (A.irrefl a h)⟩
  · obtain ⟨R, _, _, ⟨e⟩⟩ := A.exists_iso_addBounds (m := 0) (by simp)
    have hR : R ≃r flipRel R := ⟨Equiv.refl (Fin 0), @fun i => Fin.elim0 i⟩
    exact ⟨(e.trans ((addBoundsRel_congr hR).trans (addBoundsRel_flip R))).trans (relIsoFlip e.symm)⟩
  · obtain ⟨R, hup, _, ⟨e⟩⟩ := A.exists_iso_addBounds (m := 1) (by simp)
    have hR : R ≃r flipRel R :=
      ⟨Equiv.refl (Fin 1), @fun i j => by
        have hij : i = j := Subsingleton.elim i j; subst hij
        exact ⟨fun h => absurd (hup i i h) (lt_irrefl i), fun h => absurd (hup i i h) (lt_irrefl i)⟩⟩
    exact ⟨(e.trans ((addBoundsRel_congr hR).trans (addBoundsRel_flip R))).trans (relIsoFlip e.symm)⟩
  · obtain ⟨R, hup, _, ⟨e⟩⟩ := A.exists_iso_addBounds (m := 2) (by simp)
    have hR : R ≃r flipRel R :=
      ⟨Equiv.swap 0 1, @fun i j => by
        fin_cases i <;> fin_cases j <;> simp [flipRel]
        · exact ⟨fun h => absurd (hup 1 1 h) (by decide), fun h => absurd (hup 0 0 h) (by decide)⟩
        · exact ⟨fun h => absurd (hup 0 0 h) (by decide), fun h => absurd (hup 1 1 h) (by decide)⟩⟩
    exact ⟨(e.trans ((addBoundsRel_congr hR).trans (addBoundsRel_flip R))).trans (relIsoFlip e.symm)⟩
  · obtain ⟨R, hup, ht, ⟨e⟩⟩ := A.exists_iso_addBounds (m := 3) (by simp)
    let m := Mask3.ofRel R
    have htm : m.isTrans = true := Mask3.ofRel_isTrans ht
    have eR : R ≃r m.rel := ⟨Equiv.refl _, @fun i j => Mask3.ofRel_rel hup i j⟩
    have e' : A.before ≃r addBoundsRel m.rel := e.trans (addBoundsRel_congr eR)
    have hd_ab : degreeProfile (addBoundsRel m.rel) =
        dualDegreeProfile (degreeProfile (addBoundsRel m.rel)) :=
      (degreeProfile_congr e').symm.trans (hdeg.trans (congrArg dualDegreeProfile (degreeProfile_congr e')))
    have hd_m := degreeProfile_addBounds_selfDual_imp_int m.rel hd_ab
    let ds : List (ℕ × ℕ) :=
      [(b2n m.e01 + b2n m.e02, 0), (b2n m.e12, b2n m.e01), (0, b2n m.e02 + b2n m.e12)]
    have hds : degreeProfile m.rel = (ds : Multiset (ℕ × ℕ)) := by
      have h0 : outDeg m.rel 0 = b2n m.e01 + b2n m.e02 ∧ inDeg m.rel 0 = 0 := by
        cases m; rename_i a b c; cases a <;> cases b <;> cases c <;> decide
      have h1 : outDeg m.rel 1 = b2n m.e12 ∧ inDeg m.rel 1 = b2n m.e01 := by
        cases m; rename_i a b c; cases a <;> cases b <;> cases c <;> decide
      have h2 : outDeg m.rel 2 = 0 ∧ inDeg m.rel 2 = b2n m.e02 + b2n m.e12 := by
        cases m; rename_i a b c; cases a <;> cases b <;> cases c <;> decide
      change ((Finset.univ : Finset (Fin 3)).val.map fun x => (outDeg m.rel x, inDeg m.rel x)) = _
      have hu : (Finset.univ : Finset (Fin 3)).val = ([0, 1, 2] : List (Fin 3)) := by decide
      rw [hu]
      simp [ds, h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]
    rw [hds] at hd_m
    have hcnt := multiset_eq_of_list_count_eq hd_m
    dsimp only [ds] at hcnt
    have hck := selfDualDegCheck3_all m
    simp only [htm, Bool.not_true, Bool.false_or, selfDualDegCheck3, hcnt, ↓reduceIte] at hck
    obtain ⟨esd⟩ := hasIso3_sound hck
    exact ⟨(e'.trans ((addBoundsRel_congr esd).trans (addBoundsRel_flip m.rel))).trans (relIsoFlip e'.symm)⟩
  · obtain ⟨R, hup, ht, ⟨e⟩⟩ := A.exists_iso_addBounds (m := 4) (by simp)
    let m := Mask4.ofRel R
    have htm : m.isTrans = true := Mask4.ofRel_isTrans ht
    have eR : R ≃r m.rel := ⟨Equiv.refl _, @fun i j => Mask4.ofRel_rel hup i j⟩
    have e' : A.before ≃r addBoundsRel m.rel := e.trans (addBoundsRel_congr eR)
    have hd_ab : degreeProfile (addBoundsRel m.rel) =
        dualDegreeProfile (degreeProfile (addBoundsRel m.rel)) :=
      (degreeProfile_congr e').symm.trans (hdeg.trans (congrArg dualDegreeProfile (degreeProfile_congr e')))
    have hd_m := degreeProfile_addBounds_selfDual_imp_int m.rel hd_ab
    let ds : List (ℕ × ℕ) :=
      [(m.outDegNat 0, m.inDegNat 0), (m.outDegNat 1, m.inDegNat 1),
       (m.outDegNat 2, m.inDegNat 2), (m.outDegNat 3, m.inDegNat 3)]
    have hds : degreeProfile m.rel = (ds : Multiset (ℕ × ℕ)) := by
      change ((Finset.univ : Finset (Fin 4)).val.map fun x => (outDeg m.rel x, inDeg m.rel x)) = _
      have hu : (Finset.univ : Finset (Fin 4)).val = ([0, 1, 2, 3] : List (Fin 4)) := by decide
      rw [hu]
      simp [ds, m.outDeg_eq, m.inDeg_eq]
    rw [hds] at hd_m
    have hcnt := multiset_eq_of_list_count_eq hd_m
    dsimp only [ds] at hcnt
    have hck := selfDualDegCheck4_all m
    simp only [htm, Bool.not_true, Bool.false_or, selfDualDegCheck4, hcnt, ↓reduceIte] at hck
    obtain ⟨esd⟩ := hasIso4_sound hck
    exact ⟨(e'.trans ((addBoundsRel_congr esd).trans (addBoundsRel_flip m.rel))).trans (relIsoFlip e'.symm)⟩
  · obtain ⟨R, hup, ht, ⟨e⟩⟩ := A.exists_iso_addBounds (m := 5) (by simp)
    let m := Mask5.ofRel R
    have htm : m.isTrans = true := Mask5.ofRel_isTrans ht
    have eR : R ≃r m.rel := ⟨Equiv.refl _, @fun i j => Mask5.ofRel_rel hup i j⟩
    have e' : A.before ≃r addBoundsRel m.rel := e.trans (addBoundsRel_congr eR)
    have hd_ab : degreeProfile (addBoundsRel m.rel) =
        dualDegreeProfile (degreeProfile (addBoundsRel m.rel)) :=
      (degreeProfile_congr e').symm.trans (hdeg.trans (congrArg dualDegreeProfile (degreeProfile_congr e')))
    have hd_m := degreeProfile_addBounds_selfDual_imp_int m.rel hd_ab
    let ds : List (ℕ × ℕ) :=
      [(m.outDegNat 0, m.inDegNat 0), (m.outDegNat 1, m.inDegNat 1),
       (m.outDegNat 2, m.inDegNat 2), (m.outDegNat 3, m.inDegNat 3),
       (m.outDegNat 4, m.inDegNat 4)]
    have hds : degreeProfile m.rel = (ds : Multiset (ℕ × ℕ)) := by
      change ((Finset.univ : Finset (Fin 5)).val.map fun x => (outDeg m.rel x, inDeg m.rel x)) = _
      have hu : (Finset.univ : Finset (Fin 5)).val = ([0, 1, 2, 3, 4] : List (Fin 5)) := by decide
      rw [hu]
      simp [ds, m.outDeg_eq, m.inDeg_eq]
    rw [hds] at hd_m
    have hcnt := multiset_eq_of_list_count_eq hd_m
    dsimp only [ds] at hcnt
    have hck := selfDualDegCheck5_all m
    simp only [htm, Bool.not_true, Bool.false_or, selfDualDegCheck5, hcnt, ↓reduceIte] at hck
    obtain ⟨esd⟩ := hasIso5_sound hck
    exact ⟨(e'.trans ((addBoundsRel_congr esd).trans (addBoundsRel_flip m.rel))).trans (relIsoFlip e'.symm)⟩

/-- Strict order-isomorphism uniqueness for `n <= 7`:
`(chainHistogram, intervalAbundance, degreeProfile)` uniquely determines every
bounded causal set of size `n <= 7` up to direct order-isomorphism (no time-reversal
ambiguity remains). -/
theorem bounded_le_seven_unique_strict_iso {n : ℕ} (hn : n ≤ 7)
    (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before] [DecidableRel B.before]
    (hch : ∀ k, chainHistogram A.before k = chainHistogram B.before k)
    (hiv : ∀ k, intervalAbundance A.before k = intervalAbundance B.before k)
    (hdeg : degreeProfile A.before = degreeProfile B.before) :
    Nonempty (A.before ≃r B.before) := by
  have hiod := bounded_le_seven_unique_with_degreeProfile_isoOrDual hn A B hch hiv (Or.inl hdeg)
  rcases hiod with h | h
  · exact h
  · obtain ⟨e⟩ := h
    have hsd_deg : degreeProfile A.before = dualDegreeProfile (degreeProfile A.before) :=
      (degreeProfile_congr e).trans ((degreeProfile_flip B.before).trans (congrArg dualDegreeProfile hdeg.symm))
    obtain ⟨esd⟩ := selfDual_of_selfDual_deg_le7 hn A hsd_deg
    exact ⟨(esd.trans (relIsoFlip e)).trans (relIsoFlipFlip B.before)⟩

/-! ## Section 6: Exact global minimality (`IsLeast`) theorems and master theorem -/

/-- Agreement on chain histograms and interval abundances. -/
def SameChainsAndIntervals {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : BoundedCausalSet α) (B : BoundedCausalSet β)
    [DecidableRel A.before] [DecidableRel B.before] : Prop :=
  (∀ k, chainHistogram A.before k = chainHistogram B.before k) ∧
  (∀ k, intervalAbundance A.before k = intervalAbundance B.before k)

/-- Agreement on all five invariants: chains, intervals, antichains, full degree
profile, and every induced three-event subposet count. -/
def SameFiveInvariants {α β : Type*} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]
    (A : BoundedCausalSet α) (B : BoundedCausalSet β)
    [DecidableRel A.before] [DecidableRel B.before] : Prop :=
  (∀ k, chainHistogram A.before k = chainHistogram B.before k) ∧
  (∀ k, intervalAbundance A.before k = intervalAbundance B.before k) ∧
  (∀ k, antichainHistogram A.before k = antichainHistogram B.before k) ∧
  degreeProfile A.before = degreeProfile B.before ∧
  (∀ t : Subposet3, subposet3Count A.before t = subposet3Count B.before t)

/-- Exact global minimum `n = 7` for `(chainHistogram, intervalAbundance)`
ambiguity among bounded causal sets (up to isomorphism and time-reversal). -/
theorem exact_global_minimum_chains_intervals_is_seven :
    IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        SameChainsAndIntervals A B ∧ ¬ IsoOrDual A.before B.before}
      7 := by
  refine ⟨⟨P7a, P7b, inferInstance, inferInstance,
    ⟨fun k => (P7a_chainHistogram k).trans (P7b_chainHistogram k).symm,
     fun k => (P7a_intervalAbundance k).trans (P7b_intervalAbundance k).symm⟩,
    P7_not_isoOrDual⟩, ?_⟩
  rintro n ⟨A, B, _, _, ⟨hch, hiv⟩, hne⟩
  by_contra hlt
  have hle : n ≤ 6 := by omega
  exact hne (bounded_le_six_unique_isoOrDual hle A B hch hiv)

/-- Exact global minimum `n = 8` for `(chainHistogram, intervalAbundance,
antichainHistogram)` ambiguity among bounded causal sets (up to `IsoOrDual`). -/
theorem exact_global_minimum_chains_intervals_antichains_is_eight :
    IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        (∀ k, chainHistogram A.before k = chainHistogram B.before k) ∧
        (∀ k, intervalAbundance A.before k = intervalAbundance B.before k) ∧
        (∀ k, antichainHistogram A.before k = antichainHistogram B.before k) ∧
        ¬ IsoOrDual A.before B.before}
      8 := by
  refine ⟨⟨P8a, P8b, inferInstance, inferInstance,
    fun k => (P8a_chainHistogram k).trans (P8b_chainHistogram k).symm,
    fun k => (P8a_intervalAbundance k).trans (P8b_intervalAbundance k).symm,
    fun k => (P8a_antichainHistogram k).trans (P8b_antichainHistogram k).symm,
    P8_not_isoOrDual⟩, ?_⟩
  rintro n ⟨A, B, _, _, hch, hiv, hanti, hne⟩
  by_contra hlt
  have hle : n ≤ 7 := by omega
  exact hne (bounded_le_seven_unique_with_antichains hle A B hch hiv hanti)

/-- Exact global minimum `n = 8` for the full five-invariant tuple
`(chains, intervals, antichains, degreeProfile, all 3-event subposets)`
both up to `IsoOrDual` and up to strict order-isomorphism. -/
theorem exact_global_minimum_five_invariants_is_eight :
    IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        SameFiveInvariants A B ∧ ¬ IsoOrDual A.before B.before}
      8 ∧
    IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        SameFiveInvariants A B ∧ IsEmpty (A.before ≃r B.before)}
      8 := by
  have hsame : SameFiveInvariants P8a P8b :=
    ⟨fun k => (P8a_chainHistogram k).trans (P8b_chainHistogram k).symm,
     fun k => (P8a_intervalAbundance k).trans (P8b_intervalAbundance k).symm,
     fun k => (P8a_antichainHistogram k).trans (P8b_antichainHistogram k).symm,
     P8_degreeProfile_eq,
     fun t => (P8a_subposet3Count t).trans (P8b_subposet3Count t).symm⟩
  constructor
  · refine ⟨⟨P8a, P8b, inferInstance, inferInstance, hsame, P8_not_isoOrDual⟩, ?_⟩
    rintro n ⟨A, B, _, _, ⟨hch, hiv, hanti, _, _⟩, hne⟩
    by_contra hlt
    exact hne (bounded_le_seven_unique_with_antichains (by omega) A B hch hiv hanti)
  · refine ⟨⟨P8a, P8b, inferInstance, inferInstance, hsame,
      ⟨fun e => P8_not_isoOrDual (Or.inl ⟨e⟩)⟩⟩, ?_⟩
    rintro n ⟨A, B, _, _, ⟨hch, hiv, _, hdeg, _⟩, hemp⟩
    by_contra hlt
    exact hemp.false (Classical.choice (bounded_le_seven_unique_strict_iso (by omega) A B hch hiv hdeg))

/-- Master theorem packaging the complete global minimality hierarchy for
bounded causal set reconstruction and four-event invariant separation. -/
theorem causal_set_global_minimality_and_four_event_invariants_master :
    -- (1) Exact global minimum n = 7 for (chainHistogram, intervalAbundance) mod IsoOrDual
    IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        SameChainsAndIntervals A B ∧ ¬ IsoOrDual A.before B.before}
      7 ∧
    -- (2) Explicit graded (height 4) Fin 7 pair (P7a, P7b) realizing the unique n = 7 collision,
    --     separated by antichains, degree profile (even up to time-reversal), and 3-event subposets
    (IsGraded P7a 4 ∧ IsGraded P7b 4 ∧
      SameChainsAndIntervals P7a P7b ∧ ¬ IsoOrDual P7a.before P7b.before ∧
      antichainHistogram P7a.before 3 = 1 ∧ antichainHistogram P7b.before 3 = 0 ∧
      degreeProfile P7a.before ≠ degreeProfile P7b.before ∧
      degreeProfile P7a.before ≠ dualDegreeProfile (degreeProfile P7b.before) ∧
      subposet3Count P7a.before .antichain3 = 1 ∧ subposet3Count P7b.before .antichain3 = 0) ∧
    -- (3) Exact global minimum n = 8 for the full five-invariant tuple (mod IsoOrDual and mod Iso)
    (IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        SameFiveInvariants A B ∧ ¬ IsoOrDual A.before B.before}
      8 ∧
     IsLeast
      {n : ℕ | ∃ (A B : BoundedCausalSet (Fin n)) (_ : DecidableRel A.before)
        (_ : DecidableRel B.before),
        SameFiveInvariants A B ∧ IsEmpty (A.before ≃r B.before)}
      8) ∧
    -- (4) Explicit graded (height 3) Fin 8 pair (P8a, P8b) agreeing on all five invariants,
    --     neither order-isomorphic nor time-dual, separated by the 4-event square/crown
    (IsGraded P8a 3 ∧ IsGraded P8b 3 ∧
      SameFiveInvariants P8a P8b ∧
      IsEmpty (P8a.before ≃r P8b.before) ∧
      IsEmpty (P8a.before ≃r flipRel P8b.before) ∧
      ¬ HasSquare P8a.before ∧ HasSquare P8b.before ∧
      squareCount P8a.before = 0 ∧ squareCount P8b.before = 1) := by
  refine ⟨exact_global_minimum_chains_intervals_is_seven,
    ⟨P7a_isGraded, P7b_isGraded,
      ⟨fun k => (P7a_chainHistogram k).trans (P7b_chainHistogram k).symm,
       fun k => (P7a_intervalAbundance k).trans (P7b_intervalAbundance k).symm⟩,
      P7_not_isoOrDual,
      P7_separated_by_antichains.1, P7_separated_by_antichains.2,
      P7_separated_by_degreeProfile.1, P7_separated_by_degreeProfile.2,
      P7_separated_by_subposet3.1, P7_separated_by_subposet3.2.1⟩,
    exact_global_minimum_five_invariants_is_eight,
    ⟨P8a_isGraded, P8b_isGraded,
      ⟨fun k => (P8a_chainHistogram k).trans (P8b_chainHistogram k).symm,
       fun k => (P8a_intervalAbundance k).trans (P8b_intervalAbundance k).symm,
       fun k => (P8a_antichainHistogram k).trans (P8b_antichainHistogram k).symm,
       P8_degreeProfile_eq,
       fun t => (P8a_subposet3Count t).trans (P8b_subposet3Count t).symm⟩,
      ⟨fun e => P8_not_isoOrDual (Or.inl ⟨e⟩)⟩,
      ⟨fun e => P8_not_isoOrDual (Or.inr ⟨e⟩)⟩,
      P8a_no_square, P8b_has_square,
      P8_squareCount.1, P8_squareCount.2⟩⟩

/-! ## Compile-time axiom firewall -/

run_cmd do
  let locals := (← Lean.getEnv).constants.map₂
  let allowed := #[``propext, ``Classical.choice, ``Quot.sound]
  unless locals.contains ``causal_set_global_minimality_and_four_event_invariants_master do
    throwError "Missing master theorem"
  let mut count : Nat := 0
  for (name, info) in locals.toList do
    if info.isTheorem then
      for dep in ← Lean.collectAxioms name do
        unless allowed.contains dep do throwError "{name} depends on {dep}"
      count := count + 1
  Lean.logInfo m!"Checked the transitive foundations of {count} local theorems."

end DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
