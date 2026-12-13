import DDF.History.CanonFormationAndTextualTransmission

/-!
# Crossing triples and finite modal depth

Deleting witnesses restricts each marker to the surviving tips. A crossing survives
exactly when all three of its tips survive. On immediate-grounding frames, modal
depth bounds how far a formula can detect the end of a chain.
-/

namespace DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit

open DDF.History.CanonFormationAndTextualTransmission
open DDF.Foundations.CausalGraphsAndProvenance
open DDF.Foundations.ModalAndOntology (KripkeFrame)

universe u v

section StemmaRepair

variable {Tip : Type u} {Mark : Type v}

/-- The order records the roles of the three tips in an obstruction. -/
structure TipTriple (Tip : Type u) where
  shared : Tip
  left : Tip
  right : Tip

def TipTriple.Crosses (t : TipTriple Tip) (A B : Finset Tip) : Prop :=
  (t.shared ∈ A ∧ t.shared ∈ B) ∧
  (t.left ∈ A ∧ t.left ∉ B) ∧ (t.right ∈ B ∧ t.right ∉ A)

def TipTriple.tips [DecidableEq Tip] (t : TipTriple Tip) : Finset Tip :=
  {t.shared, t.left, t.right}

private theorem hits_tips_iff [DecidableEq Tip] (D : Finset Tip) (t : TipTriple Tip) :
    (D ∩ t.tips).Nonempty ↔ t.shared ∈ D ∨ t.left ∈ D ∨ t.right ∈ D := by
  constructor
  · rintro ⟨i, hi⟩
    obtain ⟨deleted, member⟩ := Finset.mem_inter.mp hi
    simp only [TipTriple.tips, Finset.mem_insert, Finset.mem_singleton] at member
    rcases member with rfl | rfl | rfl <;> tauto
  · rintro (h | h | h)
    · exact ⟨t.shared, Finset.mem_inter.mpr ⟨h, by simp [TipTriple.tips]⟩⟩
    · exact ⟨t.left, Finset.mem_inter.mpr ⟨h, by simp [TipTriple.tips]⟩⟩
    · exact ⟨t.right, Finset.mem_inter.mpr ⟨h, by simp [TipTriple.tips]⟩⟩

def HitsCrossingTriples [DecidableEq Tip] (rows : Mark → Finset Tip) (D : Finset Tip) : Prop :=
  ∀ a b (t : TipTriple Tip), t.Crosses (rows a) (rows b) → (D ∩ t.tips).Nonempty

variable [DecidableEq Tip]

abbrev Survivor (D : Finset Tip) := {i : Tip // i ∉ D}

abbrev SurvivingMark (rows : Mark → Finset Tip) (D : Finset Tip) :=
  {m : Mark // (rows m \ D).Nonempty}

/-- Marker identities are retained even if two rows become equal after restriction. -/
def restrictedTable (rows : Mark → Finset Tip) (D : Finset Tip)
    (m : SurvivingMark rows D) (i : Survivor D) : Bool :=
  decide (i.val ∈ rows m.val)

variable [Fintype Tip] [Fintype Mark]

def support (table : Mark → Tip → Bool) (m : Mark) : Finset Tip :=
  Finset.univ.filter fun i => table m i = true

/-- The full set and singleton tips added by the catalogue cannot create a crossing. -/
theorem catalogue_laminar_iff (table : Mark → Tip → Bool) :
    Laminar (catalogue table) ↔
      ∀ a b (t : TipTriple Tip), ¬ t.Crosses (support table a) (support table b) := by
  rw [laminar_catalogue_of_rows]
  constructor
  · intro hrows a b t h
    rcases hrows a b t.shared (Finset.mem_filter.mp h.1.1).2 (Finset.mem_filter.mp h.1.2).2 with
      hab | hba
    · exact h.2.1.2 (hab h.2.1.1)
    · exact h.2.2.2 (hba h.2.2.1)
  · intro clear a b i ha hb
    by_contra! neither
    obtain ⟨j, ja, jb⟩ := Finset.not_subset.mp neither.1
    obtain ⟨k, kb, ka⟩ := Finset.not_subset.mp neither.2
    exact clear a b ⟨i, j, k⟩
      ⟨⟨Finset.mem_filter.mpr ⟨Finset.mem_univ _, ha⟩,
        Finset.mem_filter.mpr ⟨Finset.mem_univ _, hb⟩⟩, ⟨ja, jb⟩, ⟨kb, ka⟩⟩

omit [Fintype Mark] in
private theorem crosses_restricted_iff (rows : Mark → Finset Tip) (D : Finset Tip)
    (a b : SurvivingMark rows D) (t : TipTriple (Survivor D)) :
    t.Crosses (support (restrictedTable rows D) a) (support (restrictedTable rows D) b) ↔
      (TipTriple.mk t.shared.val t.left.val t.right.val).Crosses (rows a.val) (rows b.val) := by
  simp [TipTriple.Crosses, support, restrictedTable]

theorem restricted_laminar_iff_hits_crossing_triples (rows : Mark → Finset Tip) (D : Finset Tip) :
    Laminar (catalogue (restrictedTable rows D)) ↔ HitsCrossingTriples rows D := by
  rw [catalogue_laminar_iff]
  constructor
  · intro clear a b t cross
    rw [hits_tips_iff]
    by_contra! kept
    let s : TipTriple (Survivor D) :=
      ⟨⟨t.shared, kept.1⟩, ⟨t.left, kept.2.1⟩, ⟨t.right, kept.2.2⟩⟩
    let a' : SurvivingMark rows D := ⟨a, t.shared, Finset.mem_sdiff.mpr ⟨cross.1.1, kept.1⟩⟩
    let b' : SurvivingMark rows D := ⟨b, t.shared, Finset.mem_sdiff.mpr ⟨cross.1.2, kept.1⟩⟩
    exact clear a' b' s ((crosses_restricted_iff rows D a' b' s).mpr cross)
  · intro hits a b t cross
    have original := (crosses_restricted_iff rows D a b t).mp cross
    rcases (hits_tips_iff D _).mp (hits a.val b.val _ original) with h | h | h
    · exact t.shared.property h
    · exact t.left.property h
    · exact t.right.property h

/-- A realization supplies an actual ranked copying graph and reproduces every table entry. -/
def HasResolvedMarkedStemma (table : Mark → Tip → Bool) : Prop :=
  ∃ (W : Type u) (G : RankedDAG W) (T : Stemma G) (label : Tip → W) (E : Mark → ConjunctiveError G),
    Resolved G label ∧ Marked T label E ∧ collation label E = table

theorem tip_deletion_repairs_stemma_iff_hits_crossing_triples
    (rows : Mark → Finset Tip) (D : Finset Tip) (survivor : ∃ i, i ∉ D) :
    HasResolvedMarkedStemma (restrictedTable rows D) ↔ HitsCrossingTriples rows D := by
  rw [← restricted_laminar_iff_hits_crossing_triples]
  constructor
  · rintro ⟨W, G, T, label, E, _, _, eq⟩
    rw [← eq]
    exact laminar_of_stemma T label E
  · intro lam
    obtain ⟨i, hi⟩ := survivor
    let _ : Nonempty (Survivor D) := ⟨⟨i, hi⟩⟩
    have seen (m : SurvivingMark rows D) : ∃ j, restrictedTable rows D m j = true := by
      obtain ⟨j, hj⟩ := m.property
      obtain ⟨inRow, kept⟩ := Finset.mem_sdiff.mp hj
      exact ⟨⟨j, kept⟩, decide_eq_true inRow⟩
    obtain ⟨T, label, E, realized⟩ := realize_laminar (restrictedTable rows D) seen lam
    exact ⟨_, _, T, label, E, realized⟩

omit [Fintype Tip] [Fintype Mark] in
/-- Choosing a deleted tip in each disjoint obstruction embeds the packing into the deletion set. -/
theorem disjoint_crossing_triples_card_le (rows : Mark → Finset Tip) (D : Finset Tip)
    (hits : HitsCrossingTriples rows D) {m : ℕ} (pack : Fin m → TipTriple Tip)
    (cross : ∀ q, ∃ a b, (pack q).Crosses (rows a) (rows b))
    (disjoint : Pairwise fun p q => Disjoint (pack p).tips (pack q).tips) : m ≤ D.card := by
  classical
  have met (q : Fin m) : (D ∩ (pack q).tips).Nonempty := by
    obtain ⟨a, b, h⟩ := cross q
    exact hits a b _ h
  choose x hx using met
  let f (q : Fin m) : ↥D := ⟨x q, (Finset.mem_inter.mp (hx q)).1⟩
  have inj : Function.Injective f := by
    intro p q eq
    by_contra ne
    have same : x p = x q := congrArg Subtype.val eq
    exact Finset.disjoint_left.mp (disjoint ne) ((Finset.mem_inter.mp (hx p)).2)
      (same ▸ (Finset.mem_inter.mp (hx q)).2)
  simpa using Fintype.card_le_of_injective f inj

namespace CrossingCore

/-- Any crossing triple between two marker supports rules out every single-parent stemma
realization of the collation table, on any ranked transmission graph. -/
theorem collation_ne_of_crossing {W : Type*} {G : RankedDAG W} (T : Stemma G)
    (tip : Tip → W) (E : Mark → ConjunctiveError G)
    {table : Mark → Tip → Bool} {a b : Mark} {t : TipTriple Tip}
    (h : t.Crosses (support table a) (support table b)) :
    collation tip E ≠ table := by
  intro eq
  have lam := laminar_of_stemma T tip E
  rw [eq, catalogue_laminar_iff] at lam
  exact lam a b t h

/-- Exact minimum tip-deletion repair cost when a deletion set `D₀` of size `k` hits all
crossing triples while leaving a survivor and no hitting set has size strictly below `k`. -/
theorem repair_cost_isLeast (rows : Mark → Finset Tip) {k : ℕ}
    (D₀ : Finset Tip) (hcard : D₀.card = k) (hsurv : ∃ i, i ∉ D₀)
    (hhits : HitsCrossingTriples rows D₀)
    (hlb : ∀ D : Finset Tip, HitsCrossingTriples rows D → k ≤ D.card) :
    IsLeast {n : ℕ | ∃ D : Finset Tip, D.card = n ∧ (∃ i, i ∉ D) ∧
      HasResolvedMarkedStemma (restrictedTable rows D)} k := by
  refine ⟨⟨D₀, hcard, hsurv,
    (tip_deletion_repairs_stemma_iff_hits_crossing_triples rows D₀ hsurv).2 hhits⟩, ?_⟩
  rintro n ⟨D, rfl, hDsurv, hstemma⟩
  exact hlb D ((tip_deletion_repairs_stemma_iff_hits_crossing_triples rows D hDsurv).1 hstemma)

/-- Specialization to exact repair cost one: deleting a single tip `d` repairs the stemma
whenever `{d}` hits every crossing triple, another tip `s ≠ d` survives, and at least one
crossing triple exists. -/
theorem repair_cost_isLeast_one (rows : Mark → Finset Tip)
    (d s : Tip) (hsd : s ≠ d) (hhits : HitsCrossingTriples rows {d})
    {a b : Mark} {t : TipTriple Tip} (hcross : t.Crosses (rows a) (rows b)) :
    IsLeast {n : ℕ | ∃ D : Finset Tip, D.card = n ∧ (∃ i, i ∉ D) ∧
      HasResolvedMarkedStemma (restrictedTable rows D)} 1 := by
  refine repair_cost_isLeast rows {d} (Finset.card_singleton d)
    ⟨s, by simp [hsd]⟩ hhits ?_
  intro D hD
  exact Finset.card_pos.mpr ((hD a b t hcross).mono Finset.inter_subset_left)

omit [DecidableEq Tip] [Fintype Mark] in
/-- Every crossing triple in an arbitrary binary collation table embeds `MixedCopy`'s
canonical 2-by-3 contaminated collation as an injective sub-table. -/
theorem crossing_factors_through_mixedCopy {table : Mark → Tip → Bool} {a b : Mark}
    {t : TipTriple Tip} (h : t.Crosses (support table a) (support table b)) :
    let markerMap : Bool → Mark := fun s => if s then b else a
    let tipMap : Fin 3 → Tip := fun i =>
      match i with
      | ⟨0, _⟩ => t.left
      | ⟨1, _⟩ => t.shared
      | ⟨2, _⟩ => t.right
    Function.Injective markerMap ∧ Function.Injective tipMap ∧
    ∀ (s : Bool) (i : Fin 3),
      table (markerMap s) (tipMap i) =
        collation MixedCopy.Node.copy (MixedCopy.error Finset.univ) s i := by
  have hsa : table a t.shared = true := (Finset.mem_filter.mp h.1.1).2
  have hsb : table b t.shared = true := (Finset.mem_filter.mp h.1.2).2
  have hla : table a t.left = true := (Finset.mem_filter.mp h.2.1.1).2
  have hlb : table b t.left = false :=
    Bool.eq_false_iff.mpr fun hc => h.2.1.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hrb : table b t.right = true := (Finset.mem_filter.mp h.2.2.1).2
  have hra : table a t.right = false :=
    Bool.eq_false_iff.mpr fun hc => h.2.2.2 (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hc⟩)
  have hab : a ≠ b := fun eq => by rw [eq, hlb] at hla; exact Bool.noConfusion hla
  have hls : t.left ≠ t.shared := fun eq => by rw [eq, hsb] at hlb; exact Bool.noConfusion hlb
  have hlr : t.left ≠ t.right := fun eq => by rw [eq, hrb] at hlb; exact Bool.noConfusion hlb
  have hsr : t.shared ≠ t.right := fun eq => by rw [eq, hra] at hsa; exact Bool.noConfusion hsa
  refine ⟨?_, ?_, ?_⟩
  · intro s₁ s₂ heq
    cases s₁ <;> cases s₂ <;> simp_all [Ne.symm hab]
  · intro i j heq
    fin_cases i <;> fin_cases j <;> simp_all
  · intro s i
    cases s <;> fin_cases i <;>
      simp [hla, hsa, hra, hlb, hsb, hrb, collation, MixedCopy.error, MixedCopy.reading,
        MixedCopy.supplies]

/-- Flip a marker support to its complement inside `Finset.univ` when `flip = true`. -/
def repolarize (flip : Bool) (A : Finset Tip) : Finset Tip :=
  if flip then Aᶜ else A

/-- Repolarize each row of a binary collation table according to `flip : Mark → Bool`. -/
def repolarizeTable (flip : Mark → Bool) (table : Mark → Tip → Bool) (m : Mark) (i : Tip) :
    Bool :=
  if flip m then !(table m i) else table m i

omit [Fintype Mark] in
/-- **Four-Gamete Test:** Two marker supports `A` and `B` exhibit a crossing triple under
every choice of marker polarities `(pa, pb)` if and only if all four binary gamete
patterns `(1,1)`, `(1,0)`, `(0,1)`, and `(0,0)` are witnessed by tips. -/
theorem crossing_survives_all_polarities_iff (A B : Finset Tip) :
    (∀ pa pb : Bool, ∃ t : TipTriple Tip,
      t.Crosses (repolarize pa A) (repolarize pb B)) ↔
      (A ∩ B).Nonempty ∧ (A \ B).Nonempty ∧ (B \ A).Nonempty ∧ ((A ∪ B)ᶜ).Nonempty := by
  constructor
  · intro hall
    obtain ⟨t, ht⟩ := hall false false
    obtain ⟨s, hs⟩ := hall true true
    refine ⟨⟨t.shared, Finset.mem_inter.mpr ht.1⟩,
      ⟨t.left, Finset.mem_sdiff.mpr ht.2.1⟩,
      ⟨t.right, Finset.mem_sdiff.mpr ht.2.2⟩,
      ⟨s.shared, ?_⟩⟩
    have ha : s.shared ∉ A := by simpa [repolarize] using hs.1.1
    have hb : s.shared ∉ B := by simpa [repolarize] using hs.1.2
    simp [ha, hb]
  · rintro ⟨⟨x₁₁, h₁₁⟩, ⟨x₁₀, h₁₀⟩, ⟨x₀₁, h₀₁⟩, ⟨x₀₀, h₀₀⟩⟩ pa pb
    obtain ⟨h₁₁A, h₁₁B⟩ := Finset.mem_inter.mp h₁₁
    obtain ⟨h₁₀A, h₁₀B⟩ := Finset.mem_sdiff.mp h₁₀
    obtain ⟨h₀₁B, h₀₁A⟩ := Finset.mem_sdiff.mp h₀₁
    have h₀₀' : x₀₀ ∉ A ∧ x₀₀ ∉ B := by simpa [Finset.mem_compl, Finset.mem_union] using h₀₀
    cases pa <;> cases pb
    · exact ⟨⟨x₁₁, x₁₀, x₀₁⟩,
        by simp [TipTriple.Crosses, repolarize, h₁₁A, h₁₁B, h₁₀A, h₁₀B, h₀₁A, h₀₁B]⟩
    · exact ⟨⟨x₁₀, x₁₁, x₀₀⟩,
        by simp [TipTriple.Crosses, repolarize, h₁₁A, h₁₁B, h₁₀A, h₁₀B, h₀₀'.1, h₀₀'.2]⟩
    · exact ⟨⟨x₀₁, x₀₀, x₁₁⟩,
        by simp [TipTriple.Crosses, repolarize, h₁₁A, h₁₁B, h₀₁A, h₀₁B, h₀₀'.1, h₀₀'.2]⟩
    · exact ⟨⟨x₀₀, x₀₁, x₁₀⟩,
        by simp [TipTriple.Crosses, repolarize, h₁₀A, h₁₀B, h₀₁A, h₀₁B, h₀₀'.1, h₀₀'.2]⟩

omit [Fintype Mark] in
/-- Any pair of supports whose crossing survives all polarity flips forces at least
four distinct tips. -/
theorem four_le_card_of_crossing_all_polarities {A B : Finset Tip}
    (h : ∀ pa pb : Bool, ∃ t : TipTriple Tip,
      t.Crosses (repolarize pa A) (repolarize pb B)) :
    4 ≤ Fintype.card Tip := by
  obtain ⟨⟨x₁₁, h₁₁⟩, ⟨x₁₀, h₁₀⟩, ⟨x₀₁, h₀₁⟩, ⟨x₀₀, h₀₀⟩⟩ :=
    (crossing_survives_all_polarities_iff A B).mp h
  obtain ⟨h₁₁A, h₁₁B⟩ := Finset.mem_inter.mp h₁₁
  obtain ⟨h₁₀A, h₁₀B⟩ := Finset.mem_sdiff.mp h₁₀
  obtain ⟨h₀₁B, h₀₁A⟩ := Finset.mem_sdiff.mp h₀₁
  have h₀₀' : x₀₀ ∉ A ∧ x₀₀ ∉ B := by simpa [Finset.mem_compl, Finset.mem_union] using h₀₀
  let f : Bool × Bool → Tip
    | (true, true) => x₁₁
    | (true, false) => x₁₀
    | (false, true) => x₀₁
    | (false, false) => x₀₀
  have hcode : ∀ p : Bool × Bool, (decide (f p ∈ A), decide (f p ∈ B)) = p := by
    rintro ⟨a, b⟩
    cases a <;> cases b <;> simp [f, h₁₁A, h₁₁B, h₁₀A, h₁₀B, h₀₁A, h₀₁B, h₀₀'.1, h₀₀'.2]
  have hinj : Function.Injective f := by
    intro p q hpq
    rw [← hcode p, ← hcode q, hpq]
  simpa using Fintype.card_le_of_injective f hinj

/-- On at most three tips (`Fintype.card Tip ≤ 3`), every binary collation table admits
a polarity flip that renders its entire catalogue laminar (eliminating every crossing). -/
theorem exists_resolving_polarity_of_card_le_three (hcard : Fintype.card Tip ≤ 3)
    (table : Mark → Tip → Bool) :
    ∃ flip : Mark → Bool, Laminar (catalogue (repolarizeTable flip table)) := by
  by_cases hne : Nonempty Tip
  · obtain ⟨r⟩ := hne
    refine ⟨fun m => table m r, ?_⟩
    rw [catalogue_laminar_iff]
    intro a b t hcross
    have hnot : ∀ m : Mark, r ∉ support (repolarizeTable (fun k => table k r) table) m := by
      intro m hm
      have hval := (Finset.mem_filter.mp hm).2
      cases hmr : table m r <;> simp [repolarizeTable, hmr] at hval
    have hsub : t.tips ⊆ Finset.univ.erase r := by
      intro x hx
      simp only [TipTriple.tips, Finset.mem_insert, Finset.mem_singleton] at hx
      refine Finset.mem_erase.mpr ⟨?_, Finset.mem_univ x⟩
      rintro rfl
      rcases hx with h1 | h2 | h3
      · exact hnot a (h1 ▸ hcross.1.1)
      · exact hnot a (h2 ▸ hcross.2.1.1)
      · exact hnot b (h3 ▸ hcross.2.2.1)
    have h3 : t.tips.card = 3 := by
      apply Finset.card_eq_three.mpr
      refine ⟨t.shared, t.left, t.right, ?_, ?_, ?_, rfl⟩
      · rintro h; exact hcross.2.1.2 (h ▸ hcross.1.2)
      · rintro h; exact hcross.2.2.2 (h ▸ hcross.1.1)
      · rintro h; exact hcross.2.2.2 (h ▸ hcross.2.1.1)
    have hle := Finset.card_le_card hsub
    rw [h3, Finset.card_erase_of_mem (Finset.mem_univ r), Finset.card_univ] at hle
    omega
  · refine ⟨fun _ => false, ?_⟩
    rw [catalogue_laminar_iff]
    intro a b t _
    exact hne ⟨t.shared⟩

end CrossingCore

export CrossingCore
  (collation_ne_of_crossing repair_cost_isLeast repair_cost_isLeast_one
    crossing_factors_through_mixedCopy repolarize repolarizeTable
    crossing_survives_all_polarities_iff four_le_card_of_crossing_all_polarities
    exists_resolving_polarity_of_card_le_three)

end StemmaRepair

section ModalDepth

inductive Formula where
  | top
  | atom (index : ℕ)
  | neg (φ : Formula)
  | conj (φ ψ : Formula)
  | diamond (φ : Formula)

def depth : Formula → ℕ
  | .top | .atom _ => 0
  | .neg φ => depth φ
  | .conj φ ψ => max (depth φ) (depth ψ)
  | .diamond φ => depth φ + 1

/-- Accessibility points from a state to one of its immediate grounds. -/
def Holds {W : Type*} (F : KripkeFrame W) (V : ℕ → W → Prop) : Formula → W → Prop
  | .top, _ => True
  | .atom a, w => V a w
  | .neg φ, w => ¬ Holds F V φ w
  | .conj φ ψ, w => Holds F V φ w ∧ Holds F V ψ w
  | .diamond φ, w => ∃ v, F.access w v ∧ Holds F V φ v

/-- The root is zero. The last state has index d and has no immediate ground. -/
def Chain (d : ℕ) : KripkeFrame (Fin (d + 1)) := ⟨fun x y => y.val = x.val + 1⟩

def Ray : KripkeFrame ℕ := ⟨fun x y => y = x + 1⟩

/-- Accessibility for the converse relation expresses termination along every grounding path. -/
def GroundTerminates {W : Type*} (F : KripkeFrame W) (w : W) : Prop :=
  Acc (fun v u => F.access u v) w

theorem chain_terminates (d : ℕ) (i : Fin (d + 1)) : GroundTerminates (Chain d) i := by
  apply (Subrelation.wf (r := (measure (fun x : Fin (d + 1) => d - x.val)).rel)
    (q := fun y x => (Chain d).access x y) ?_ (measure _).wf).apply
  intro y x edge
  change y.val = x.val + 1 at edge
  change d - y.val < d - x.val
  have := y.isLt
  omega

theorem ray_does_not_terminate (i : ℕ) : ¬ GroundTerminates Ray i := by
  apply not_acc_iff_exists_descending_chain.mpr
  exact ⟨fun n => i + n, Nat.add_zero _, fun _ => rfl⟩

/-- The chain uses the ray's atomic valuation at matching indices. Each diamond consumes one edge. -/
theorem chain_ray_agreement_at (d : ℕ) (V : ℕ → ℕ → Prop) (φ : Formula)
    (x : Fin (d + 1)) (budget : x.val + depth φ ≤ d) :
    Holds (Chain d) (fun a i => V a i.val) φ x ↔ Holds Ray V φ x.val := by
  induction φ generalizing x with
  | top => simp [Holds]
  | atom a => simp [Holds]
  | neg φ ih => exact not_congr (ih x budget)
  | conj φ ψ left right =>
    change x.val + max (depth φ) (depth ψ) ≤ d at budget
    exact and_congr (left x (by omega)) (right x (by omega))
  | diamond φ ih =>
    change x.val + (depth φ + 1) ≤ d at budget
    constructor
    · rintro ⟨y, edge, hy⟩
      change y.val = x.val + 1 at edge
      exact ⟨y.val, edge, (ih y (by omega)).mp hy⟩
    · rintro ⟨n, edge, hn⟩
      change n = x.val + 1 at edge
      subst n
      let y : Fin (d + 1) := ⟨x.val + 1, by omega⟩
      exact ⟨y, rfl, (ih y (by change x.val + 1 + depth φ ≤ d; omega)).mpr hn⟩

theorem chain_ray_agree_up_to_depth (d : ℕ) (V : ℕ → ℕ → Prop) (φ : Formula) (h : depth φ ≤ d) :
    Holds (Chain d) (fun a i => V a i.val) φ 0 ↔ Holds Ray V φ 0 :=
  chain_ray_agreement_at d V φ 0 (by simpa using h)

/-- The formula obtained by placing n diamonds in front of truth. -/
def diamondTop : ℕ → Formula
  | 0 => .top
  | n + 1 => .diamond (diamondTop n)

@[simp] theorem depth_diamondTop (n : ℕ) : depth (diamondTop n) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [diamondTop, depth, ih]

theorem diamondTop_chain_iff (d n : ℕ) (V : ℕ → Fin (d + 1) → Prop) (x : Fin (d + 1)) :
    Holds (Chain d) V (diamondTop n) x ↔ x.val + n ≤ d := by
  induction n generalizing x with
  | zero => simpa [diamondTop, Holds] using Nat.le_of_lt_succ x.isLt
  | succ n ih =>
    constructor
    · rintro ⟨y, edge, hy⟩
      change y.val = x.val + 1 at edge
      have := (ih y).mp hy
      omega
    · intro h
      let y : Fin (d + 1) := ⟨x.val + 1, by omega⟩
      exact ⟨y, rfl, (ih y).mpr (by change x.val + 1 + n ≤ d; omega)⟩

theorem diamondTop_ray (n : ℕ) (V : ℕ → ℕ → Prop) (x : ℕ) : Holds Ray V (diamondTop n) x := by
  induction n generalizing x with
  | zero => trivial
  | succ n ih => exact ⟨x + 1, rfl, ih (x + 1)⟩

theorem diamondTop_separates (d : ℕ) (V : ℕ → ℕ → Prop) :
    Holds Ray V (diamondTop (d + 1)) 0 ∧
      ¬ Holds (Chain d) (fun a i => V a i.val) (diamondTop (d + 1)) 0 := by
  refine ⟨diamondTop_ray _ _ _, ?_⟩
  rw [diamondTop_chain_iff]
  simp

/-- Even with constant atoms fixed in advance, no modal formula defines termination at every
root across immediate (non-transitive) grounding frames, because every formula of depth `d`
cannot distinguish `Chain d` from `Ray` at root `0`. Once the grounding relation is transitively
closed (`Relation.TransGen`), modal depth 2 already separates every finite acyclic chain from
the infinite ray `(ℕ, <)`; see `transitive_grounding_separated_at_modal_depth_two`. -/
theorem no_finite_modal_test_for_ground_termination (atoms : ℕ → Prop) :
    ¬ ∃ φ : Formula, ∀ (W : Type) (F : KripkeFrame W) (w : W),
      Holds F (fun a _ => atoms a) φ w ↔ GroundTerminates F w := by
  rintro ⟨φ, test⟩
  let d := depth φ
  have same := chain_ray_agree_up_to_depth d (fun a _ => atoms a) φ (le_refl _)
  have finite := (test _ (Chain d) 0).mpr (chain_terminates d 0)
  exact ray_does_not_terminate 0 ((test ℕ Ray 0).mp (same.mp finite))

/-- The transitive closure of an immediate grounding frame. -/
def transFrame {W : Type*} (F : KripkeFrame W) : KripkeFrame W :=
  ⟨Relation.TransGen F.access⟩

theorem transFrame_chain_access_iff (d : ℕ) (x y : Fin (d + 1)) :
    (transFrame (Chain d)).access x y ↔ x.val < y.val := by
  constructor
  · intro h
    induction h with
    | single edge =>
      change _ = _ at edge
      omega
    | tail _ edge ih =>
      change _ = _ at edge
      omega
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    induction k generalizing y with
    | zero =>
      exact Relation.TransGen.single (by change y.val = x.val + 1; omega)
    | succ k ih =>
      let z : Fin (d + 1) := ⟨x.val + 1 + k, by omega⟩
      have hxz : Relation.TransGen (Chain d).access x z := ih z (by dsimp [z]; omega) (by dsimp [z]; omega)
      exact Relation.TransGen.tail hxz (by change y.val = z.val + 1; dsimp [z]; omega)

theorem transFrame_ray_access_iff (x y : ℕ) :
    (transFrame Ray).access x y ↔ x < y := by
  constructor
  · intro h
    induction h with
    | single edge =>
      change _ = _ at edge
      omega
    | tail _ edge ih =>
      change _ = _ at edge
      omega
  · intro h
    obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_lt h
    induction k generalizing y with
    | zero =>
      exact Relation.TransGen.single (by change y = x + 1; omega)
    | succ k ih =>
      have hxz : Relation.TransGen Ray.access x (x + 1 + k) := ih (x + 1 + k) (by omega) (by omega)
      exact Relation.TransGen.tail hxz (by change y = (x + 1 + k) + 1; omega)

/-- On any terminating grounding frame, its transitive closure satisfies the depth-2 modal
formula `(¬ ◇ ⊤) ∨ ◇ (¬ ◇ ⊤)` at every terminating state, and satisfies `◇ (¬ ◇ ⊤)` at every
non-terminal terminating state. -/
theorem groundTerminates_implies_transitive_depth_two {W : Type*} (F : KripkeFrame W)
    (V : ℕ → W → Prop) {w : W} (h : GroundTerminates F w) :
    let φ : Formula := .diamond (.neg (.diamond .top))
    let ψ : Formula := .neg (.conj (.diamond .top) (.neg φ))
    Holds (transFrame F) V ψ w ∧ ((∃ u, F.access w u) → Holds (transFrame F) V φ w) := by
  dsimp only
  induction h with
  | intro w _ ih =>
    by_cases hex : ∃ u, F.access w u
    · obtain ⟨u, hwu⟩ := hex
      obtain ⟨hψu, _⟩ := ih u hwu
      have hφw : Holds (transFrame F) V (.diamond (.neg (.diamond .top))) w := by
        by_cases hexu : ∃ v, (transFrame F).access u v
        · have hφu : Holds (transFrame F) V (.diamond (.neg (.diamond .top))) u := by
            by_contra hnot
            obtain ⟨v, huv⟩ := hexu
            exact hψu ⟨⟨v, huv, trivial⟩, hnot⟩
          obtain ⟨v, huv, hterm⟩ := hφu
          exact ⟨v, Relation.TransGen.head hwu huv, hterm⟩
        · refine ⟨u, Relation.TransGen.single hwu, ?_⟩
          rintro ⟨v, huv, _⟩
          exact hexu ⟨v, huv⟩
      exact ⟨fun h => h.2 hφw, fun _ => hφw⟩
    · have hnotd : ¬ Holds (transFrame F) V (.diamond .top) w := by
        rintro ⟨v, hwv, _⟩
        induction hwv with
        | single hwu => exact hex ⟨_, hwu⟩
        | tail _ _ ih => exact ih trivial
      exact ⟨fun h => hnotd h.1, fun h => False.elim (hex h)⟩

/-- On transitive grounding frames (`Relation.TransGen`), modal depth 2 already separates
finite chains from the infinite ray `(ℕ, <)`. Specifically:
1. `φ := ◇ (¬ ◇ ⊤)` has depth 2, holds at every non-terminal state `x.val < d` of every
   finite chain `transFrame (Chain d)` (and in particular at root `0` for every `d ≥ 1`),
   fails at the already-terminal endpoint `⟨d, _⟩` (which instead satisfies `¬ ◇ ⊤`), and
   fails at every state of `transFrame Ray` (isomorphic to `(ℕ, <)`).
2. The endpoint-inclusive depth-2 formula `ψ := ¬ (◇ ⊤ ∧ ¬ ◇ (¬ ◇ ⊤))` (logically
   `(¬ ◇ ⊤) ∨ ◇ (¬ ◇ ⊤)`) holds at EVERY state of EVERY finite chain `transFrame (Chain d)`
   (and indeed every state of every finite acyclic transitive frame), yet still fails at
   EVERY state of `(ℕ, <)`. -/
theorem transitive_grounding_separated_at_modal_depth_two :
    let φ : Formula := .diamond (.neg (.diamond .top))
    let ψ : Formula := .neg (.conj (.diamond .top) (.neg φ))
    depth φ = 2 ∧ depth ψ = 2 ∧
    (∀ d (x y : Fin (d + 1)), (transFrame (Chain d)).access x y ↔ x.val < y.val) ∧
    (∀ x y : ℕ, (transFrame Ray).access x y ↔ x < y) ∧
    (∀ d (V : ℕ → Fin (d + 1) → Prop) (x : Fin (d + 1)),
      (x.val < d → Holds (transFrame (Chain d)) V φ x) ∧
      Holds (transFrame (Chain d)) V ψ x) ∧
    (∀ d (V : ℕ → Fin (d + 1) → Prop),
      ¬ Holds (transFrame (Chain d)) V φ ⟨d, Nat.lt_succ_self d⟩) ∧
    (∀ (V : ℕ → ℕ → Prop) (x : ℕ),
      ¬ Holds (transFrame Ray) V φ x ∧ ¬ Holds (transFrame Ray) V ψ x) := by
  intro φ ψ
  refine ⟨rfl, rfl, transFrame_chain_access_iff, transFrame_ray_access_iff, ?_, ?_, ?_⟩
  · intro d V x
    have hterm := groundTerminates_implies_transitive_depth_two (Chain d) V (chain_terminates d x)
    refine ⟨fun hlt => hterm.2 ⟨⟨x.val + 1, by omega⟩, rfl⟩, hterm.1⟩
  · intro d V hφ
    obtain ⟨v, hdv, _⟩ := hφ
    have hlt : d < v.val := (transFrame_chain_access_iff d ⟨d, Nat.lt_succ_self d⟩ v).mp hdv
    have hv := v.isLt
    omega
  · intro V x
    have hnoφ : ¬ Holds (transFrame Ray) V φ x := by
      rintro ⟨v, _, hnot⟩
      exact hnot ⟨v + 1, Relation.TransGen.single rfl, trivial⟩
    refine ⟨hnoφ, ?_⟩
    intro hψ
    exact hψ ⟨⟨x + 1, Relation.TransGen.single rfl, trivial⟩, hnoφ⟩

end ModalDepth

end DDF.FrontierDiscovery.StemmaObstructionHittingSetAndModalDepthLimit
