import DDF.Foundations.CausalGraphsAndProvenance
import DDF.Extensions.HermeneuticsAndGenreTyping
import DDF.History.ArchaeologyChronologyAndStratigraphy
import Mathlib

/-!
# Textual transmission and documentary authority

An indicative innovation has a single introduction, persists in copies, and must be
traceable through a supplier wherever it occurs later. Its carriers among surviving
witnesses form an observable set. A reduced stemma can be recovered from these sets
when each hidden branching point is marked and the sample distinguishes successive
branches. The recovered objects are ancestral positions and their inherited markers.

A different question concerns the use and standing of a work. Physical contents,
reading practices and explicit declarations have different witnesses. Binding
conciliar attestation is indexed by the jurisdiction and the instrument of record.
-/

namespace DDF.History.CanonFormationAndTextualTransmission

open DDF.Foundations.CausalGraphsAndProvenance Relation

variable {Witness Tip Mark : Type*}

/-- The edges of a rooted stemma are immediate copying events. -/
structure Stemma (G : RankedDAG Witness) where
  root : Witness
  rooted : ∀ w, G.Reach root w
  oneParent : ∀ {a b w}, G.edges a w → G.edges b w → a = b

/-- Local evidence conditions for an indicative error, relative to a transmission graph. -/
structure ConjunctiveError (G : RankedDAG Witness) where
  origin : Witness
  carries : Witness → Bool
  introduced : carries origin = true
  inherited : ForwardClosed G.edges (fun w => carries w = true)
  traced : ∀ w, carries w = true → w ≠ origin → ∃ p, carries p = true ∧ G.edges p w

theorem ConjunctiveError.carries_iff {G : RankedDAG Witness} (e : ConjunctiveError G)
    (w : Witness) : e.carries w = true ↔ G.Reach e.origin w :=
  G.exactCone_of_supported ⟨e.introduced, e.inherited⟩ e.traced w

/-- Every carrier distinct from an indicative error's point of origin strictly postdates
that origin under any calendar chronology compatible with the shared transmission DAG. -/
theorem error_carrier_postdates_origin {G : RankedDAG Witness} (e : ConjunctiveError G)
    {date : Witness → ℝ}
    (hc : DDF.History.ArchaeologyChronologyAndStratigraphy.Chronology G date)
    {w : Witness} (hcarries : e.carries w = true) (hne : w ≠ e.origin) :
    date e.origin < date w :=
  (DDF.History.ArchaeologyChronologyAndStratigraphy.superposition hc
    ((G.pos_iff_reach_ne e.origin w).mpr ⟨(e.carries_iff w).mp hcarries, hne.symm⟩)).1

/-- Ancestors of a single witness are comparable under single-parent copying. -/
theorem Stemma.comparable {G : RankedDAG Witness} (T : Stemma G) {a b w : Witness}
    (ha : G.Reach a w) (hb : G.Reach b w) : G.Reach a b ∨ G.Reach b a := by
  induction w using G.wellFounded.induction with
  | h w ih =>
    rcases ha.cases_tail with rfl | ⟨p, ap, pw⟩
    · exact Or.inr hb
    rcases hb.cases_tail with rfl | ⟨q, bq, qw⟩
    · exact Or.inl ha
    obtain rfl := T.oneParent pw qw
    exact ih p pw ap bq

section Clades

variable [Fintype Tip]

/-- The extant labels descending from a witness, which may itself be lost. -/
noncomputable def clade (G : RankedDAG Witness) (tip : Tip → Witness) (a : Witness) :
    Finset Tip := by
  classical
  exact Finset.univ.filter fun i => G.Reach a (tip i)

@[simp] theorem mem_clade {G : RankedDAG Witness} {tip : Tip → Witness} {a : Witness} {i : Tip} :
    i ∈ clade G tip a ↔ G.Reach a (tip i) := by classical simp [clade]

theorem clade_subset {G : RankedDAG Witness} (tip : Tip → Witness) {a b : Witness}
    (h : G.Reach a b) : clade G tip b ⊆ clade G tip a :=
  fun _ hi => mem_clade.mpr (h.trans (mem_clade.mp hi))

/-- Each pair of sets that intersect must be nested. -/
def Laminar (F : Finset (Finset Tip)) : Prop :=
  ∀ A ∈ F, ∀ B ∈ F, ∀ i ∈ A, i ∈ B → A ⊆ B ∨ B ⊆ A

theorem Stemma.nested {G : RankedDAG Witness} (T : Stemma G) {tip : Tip → Witness}
    {a b : Witness} {i : Tip} (ha : i ∈ clade G tip a) (hb : i ∈ clade G tip b) :
    clade G tip a ⊆ clade G tip b ∨ clade G tip b ⊆ clade G tip a :=
  (T.comparable (mem_clade.mp hb) (mem_clade.mp ha)).imp (clade_subset tip) (clade_subset tip)

variable [DecidableEq Tip]

/-- The catalogue is computable from a binary collation alone. The full sample and
singletons supply the root and the labelled tips, even without errors there. -/
def catalogue [Fintype Mark] (table : Mark → Tip → Bool) : Finset (Finset Tip) :=
  insert Finset.univ ((Finset.univ.image fun i : Tip => {i}) ∪
    (Finset.univ.image fun m => Finset.univ.filter fun i => table m i = true))

@[simp] theorem mem_catalogue [Fintype Mark] {table : Mark → Tip → Bool} {A : Finset Tip} :
    A ∈ catalogue table ↔ A = Finset.univ ∨ (∃ i, A = {i}) ∨
      ∃ m, A = Finset.univ.filter (fun i => table m i = true) := by
  simp only [catalogue, Finset.mem_insert, Finset.mem_union, Finset.mem_image,
    Finset.mem_univ, true_and]
  exact or_congr Iff.rfl (or_congr (exists_congr fun _ => eq_comm) (exists_congr fun _ => eq_comm))

/-- Sampling conditions for recognizing distinct ancestral positions. Each edge
leaves an extant relative on its upper side outside its lower clade. -/
structure Resolved (G : RankedDAG Witness) (tip : Tip → Witness) : Prop where
  terminal : ∀ i, clade G tip (tip i) = {i}
  represented : ∀ a, (clade G tip a).Nonempty
  split : ∀ {a b}, G.edges a b → ∃ i ∈ clade G tip a, i ∉ clade G tip b

omit [DecidableEq Tip] in
theorem Resolved.strict {G : RankedDAG Witness} {tip : Tip → Witness} (S : Resolved G tip)
    {a b : Witness} (path : G.Pos a b) : clade G tip b ⊂ clade G tip a := by
  induction path with
  | single e =>
    exact (Finset.ssubset_iff_of_subset (clade_subset tip (.single e))).2 (S.split e)
  | tail _ e ih => exact lt_of_le_of_lt (clade_subset tip (.single e)) ih

omit [DecidableEq Tip] in
theorem Resolved.reach_iff {G : RankedDAG Witness} {tip : Tip → Witness} (S : Resolved G tip)
    (T : Stemma G) (a b : Witness) : G.Reach a b ↔ clade G tip b ⊆ clade G tip a := by
  refine ⟨clade_subset tip, fun sub => ?_⟩
  obtain ⟨i, hi⟩ := S.represented b
  rcases T.comparable (mem_clade.mp (sub hi)) (mem_clade.mp hi) with h | h
  · exact h
  · by_cases eq : b = a
    · exact eq ▸ ReflTransGen.refl
    · exact (not_lt_of_ge sub (S.strict ((G.pos_iff_reach_ne b a).2 ⟨h, eq⟩))).elim

omit [DecidableEq Tip] in
theorem Resolved.injective {G : RankedDAG Witness} {tip : Tip → Witness} (S : Resolved G tip)
    (T : Stemma G) : Function.Injective (clade G tip) := by
  intro a b eq
  by_contra ne
  have path := (S.reach_iff T a b).2 eq.ge
  exact (S.strict ((G.pos_iff_reach_ne a b).2 ⟨path, ne⟩)).ne eq.symm

/-- Every hidden nonroot vertex introduces at least one observed indicative error. -/
def Marked {G : RankedDAG Witness} (T : Stemma G) (tip : Tip → Witness)
    (E : Mark → ConjunctiveError G) : Prop :=
  ∀ w, w = T.root ∨ (∃ i, w = tip i) ∨ ∃ m, w = (E m).origin

variable [Fintype Mark]

def collation {G : RankedDAG Witness} (tip : Tip → Witness) (E : Mark → ConjunctiveError G)
    (m : Mark) (i : Tip) : Bool := (E m).carries (tip i)

omit [DecidableEq Tip] [Fintype Mark] in
theorem error_clade {G : RankedDAG Witness} (tip : Tip → Witness) (E : Mark → ConjunctiveError G)
    (m : Mark) : clade G tip (E m).origin =
      Finset.univ.filter (fun i => collation tip E m i = true) := by
  apply Finset.ext
  intro i
  simp only [mem_clade, Finset.mem_filter, Finset.mem_univ, true_and]
  exact ((E m).carries_iff _).symm

theorem catalogue_eq_clades {G : RankedDAG Witness} {tip : Tip → Witness} (T : Stemma G)
    (S : Resolved G tip) {E : Mark → ConjunctiveError G} (covered : Marked T tip E)
    (A : Finset Tip) : A ∈ catalogue (collation tip E) ↔ ∃ w, A = clade G tip w := by
  have root : clade G tip T.root = Finset.univ := by ext i; simp [T.rooted]
  rw [mem_catalogue]
  constructor
  · rintro (rfl | ⟨i, rfl⟩ | ⟨m, rfl⟩)
    · exact ⟨_, root.symm⟩
    · exact ⟨_, (S.terminal i).symm⟩
    · exact ⟨_, (error_clade tip E m).symm⟩
  · rintro ⟨w, rfl⟩
    rcases covered w with rfl | ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inl root
    · exact Or.inr (Or.inl ⟨i, S.terminal i⟩)
    · exact Or.inr (Or.inr ⟨m, error_clade tip E m⟩)

/-- The canonical stemma has one vertex per observed clade. Its edges descend
along covers of inclusion, skipping no member of the catalogue. -/
def clusterDAG (F : Finset (Finset Tip)) : RankedDAG {A // A ∈ F} where
  edges A B := B ⋖ A
  rank A := Fintype.card Tip - A.val.card
  rank_lt A B edge := by
    have h := Finset.card_lt_card (show B.val ⊂ A.val from edge.lt)
    have bound := Finset.card_le_univ A.val
    omega

omit [DecidableEq Tip] in
theorem cluster_reach_iff {F : Finset (Finset Tip)} {A B : {C // C ∈ F}} :
    (clusterDAG F).Reach A B ↔ B ≤ A := by
  classical
  let _ : LocallyFiniteOrder {C // C ∈ F} :=
    LocallyFiniteOrder.ofFiniteIcc fun _ _ => Set.toFinite _
  exact reflTransGen_swap.trans le_iff_reflTransGen_covBy.symm

omit [DecidableEq Tip] in
/-- Every augmented catalogue of nonempty clusters gives a single-parent
realization exactly when its overlaps are nested. -/
theorem cluster_stemma_iff {F : Finset (Finset Tip)} (root : Finset.univ ∈ F)
    (leaves : ∀ i : Tip, {i} ∈ F) (inhabited : ∀ A ∈ F, A.Nonempty) :
    Nonempty (Stemma (clusterDAG F)) ↔ Laminar F := by
  constructor
  · rintro ⟨T⟩ A ha B hb i ia ib
    let leaf : {C // C ∈ F} := ⟨{i}, leaves i⟩
    have pa : (clusterDAG F).Reach ⟨A, ha⟩ leaf :=
      cluster_reach_iff.mpr (Finset.singleton_subset_iff.mpr ia)
    have pb : (clusterDAG F).Reach ⟨B, hb⟩ leaf :=
      cluster_reach_iff.mpr (Finset.singleton_subset_iff.mpr ib)
    exact (T.comparable pb pa).imp cluster_reach_iff.mp cluster_reach_iff.mp
  · intro lam
    refine ⟨⟨⟨_, root⟩, fun w => cluster_reach_iff.mpr (Finset.subset_univ w.val), ?_⟩⟩
    intro a b w aw bw
    obtain ⟨i, hi⟩ := inhabited w.val w.property
    change w ⋖ a at aw
    change w ⋖ b at bw
    rcases lam _ a.property _ b.property i (aw.le hi) (bw.le hi) with ab | ba
    · exact (bw.eq_or_eq aw.le ab).resolve_left aw.lt.ne'
    · exact ((aw.eq_or_eq bw.le ba).resolve_left bw.lt.ne').symm

/-- Kernel-checked reconstruction up to relabelling of hidden vertices, with
both the vertex correspondence and every immediate parent determined. -/
theorem recover_stemma {G : RankedDAG Witness} {tip : Tip → Witness} (T : Stemma G)
    (S : Resolved G tip) {E : Mark → ConjunctiveError G} (covered : Marked T tip E) :
    ∃ f : Witness ≃ {A // A ∈ catalogue (collation tip E)},
      (∀ w, (f w).val = clade G tip w) ∧
      ∀ a b, G.edges a b ↔ (clusterDAG _).edges (f a) (f b) := by
  classical
  let F := catalogue (collation tip E)
  let label (w : Witness) : {A // A ∈ F} :=
    ⟨_, (catalogue_eq_clades T S covered _).2 ⟨w, rfl⟩⟩
  have onto : Function.Surjective label := by
    intro A
    obtain ⟨w, hw⟩ := (catalogue_eq_clades T S covered _).1 A.property
    exact ⟨w, Subtype.ext hw.symm⟩
  let f := Equiv.ofBijective label ⟨fun _ _ h => S.injective T (congrArg Subtype.val h), onto⟩
  have order (a b : Witness) : f b ≤ f a ↔ G.Reach a b := (S.reach_iff T a b).symm
  refine ⟨f, fun _ => rfl, fun a b => ?_⟩
  change G.edges a b ↔ f b ⋖ f a
  constructor
  · intro edge
    refine covBy_of_eq_or_eq (S.strict (.single edge)) ?_
    intro z bz za
    obtain ⟨c, rfl⟩ := f.surjective z
    rcases ((order c b).1 bz).cases_tail with h | ⟨p, cp, pb⟩
    · exact Or.inl (congrArg f h.symm)
    · obtain rfl := T.oneParent pb edge
      have eq : f c = f p := le_antisymm za ((order c p).2 cp)
      exact Or.inr eq
  · intro cover
    rcases ((order a b).1 cover.le).cases_tail with eq | ⟨p, ap, pb⟩
    · exact (cover.lt.ne (congrArg f eq)).elim
    · have bp : f b < f p := S.strict (.single pb)
      have eq := (cover.eq_or_eq bp.le ((order a p).2 ap)).resolve_left bp.ne'
      exact f.injective eq ▸ pb

/-- Intersect all observed clades containing the group of collated witnesses. -/
def ancestralCluster (F : Finset (Finset Tip)) (group : Finset Tip) : Finset Tip :=
  Finset.univ.filter fun i => ∀ A ∈ F, group ⊆ A → i ∈ A

/-- For a nonempty group, the intersection identifies its unique latest common
ancestor. The equivalence describes all of that ancestor's own ancestors. -/
theorem recover_archetype {G : RankedDAG Witness} {tip : Tip → Witness} (T : Stemma G)
    (S : Resolved G tip) {E : Mark → ConjunctiveError G} (covered : Marked T tip E)
    (group : Finset Tip) (hg : group.Nonempty) :
    ∃! w, clade G tip w = ancestralCluster (catalogue (collation tip E)) group ∧
      ∀ a, G.Reach a w ↔ group ⊆ clade G tip a := by
  classical
  let F := catalogue (collation tip E)
  let candidates := F.filter (group ⊆ ·)
  have root : Finset.univ ∈ candidates :=
    Finset.mem_filter.mpr ⟨mem_catalogue.mpr (Or.inl rfl), Finset.subset_univ _⟩
  obtain ⟨A, hA, least⟩ := candidates.exists_min_image Finset.card ⟨_, root⟩
  obtain ⟨inF, includes⟩ := Finset.mem_filter.mp hA
  obtain ⟨w, rfl⟩ := (catalogue_eq_clades T S covered _).1 inF
  obtain ⟨i, hi⟩ := hg
  have minimal (a : Witness) (ha : group ⊆ clade G tip a) : clade G tip w ⊆ clade G tip a := by
    rcases T.nested (includes hi) (ha hi) with sub | sub
    · exact sub
    · have mem := (catalogue_eq_clades T S covered _).2 ⟨a, rfl⟩
      exact (Finset.eq_of_subset_of_card_le sub (least _ (Finset.mem_filter.mpr ⟨mem, ha⟩))).ge
  have found : clade G tip w = ancestralCluster F group := by
    ext j
    simp only [ancestralCluster, Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hj B hB hgroup
      obtain ⟨a, rfl⟩ := (catalogue_eq_clades T S covered _).1 hB
      exact minimal a hgroup hj
    · exact fun h => h _ inF includes
  exact ⟨w, ⟨found, fun a => (S.reach_iff T a w).trans
    ⟨fun sub => includes.trans sub, minimal a⟩⟩, fun v h => S.injective T (h.1.trans found.symm)⟩

/-- The intersection of the group's error profiles recovers the complete indicative
profile at its latest common ancestor, including ancestral absences. -/
theorem recover_archetypal_readings {G : RankedDAG Witness} {tip : Tip → Witness} (T : Stemma G)
    (S : Resolved G tip) {E : Mark → ConjunctiveError G} (covered : Marked T tip E)
    (group : Finset Tip) (hg : group.Nonempty) :
    ∃! w, clade G tip w = ancestralCluster (catalogue (collation tip E)) group ∧
      ∀ m, (E m).carries w = true ↔ ∀ i ∈ group, collation tip E m i = true := by
  obtain ⟨w, ⟨found, ancestors⟩, _⟩ := recover_archetype T S covered group hg
  refine ⟨w, ⟨found, fun m => ?_⟩, fun v hv => S.injective T (hv.1.trans found.symm)⟩
  rw [(E m).carries_iff, ancestors]
  exact ⟨fun h i hi => ((E m).carries_iff _).2 (mem_clade.mp (h hi)),
    fun h i hi => mem_clade.mpr (((E m).carries_iff _).1 (h i hi))⟩

/-- The full tip set and singleton tips added by `catalogue table` never create a crossing,
so `Laminar (catalogue table)` holds iff every overlapping pair of marker rows is nested. -/
theorem laminar_catalogue_of_rows (table : Mark → Tip → Bool) :
    Laminar (catalogue table) ↔
      ∀ m n : Mark, ∀ i : Tip,
        table m i = true → table n i = true →
        (Finset.univ.filter fun j => table m j = true) ⊆
          (Finset.univ.filter fun j => table n j = true) ∨
        (Finset.univ.filter fun j => table n j = true) ⊆
          (Finset.univ.filter fun j => table m j = true) := by
  constructor
  · intro lam m n i hm hn
    exact lam _ (mem_catalogue.mpr (Or.inr (Or.inr ⟨m, rfl⟩)))
      _ (mem_catalogue.mpr (Or.inr (Or.inr ⟨n, rfl⟩))) i
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
      (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)
  · intro hrows A hA B hB i ia ib
    rcases mem_catalogue.mp hA with rfl | ⟨j, rfl⟩ | ⟨m, rfl⟩
    · exact Or.inr (Finset.subset_univ _)
    · obtain rfl := Finset.mem_singleton.mp ia
      exact Or.inl (Finset.singleton_subset_iff.mpr ib)
    rcases mem_catalogue.mp hB with rfl | ⟨j, rfl⟩ | ⟨n, rfl⟩
    · exact Or.inl (Finset.subset_univ _)
    · obtain rfl := Finset.mem_singleton.mp ib
      exact Or.inr (Finset.singleton_subset_iff.mpr ia)
    exact hrows m n i (Finset.mem_filter.mp ia).2 (Finset.mem_filter.mp ib).2

/-- Crossing rows rule out every single-parent history with indicative errors,
including histories with additional lost or unmarked vertices. -/
theorem laminar_of_stemma {G : RankedDAG Witness} (T : Stemma G) (tip : Tip → Witness)
    (E : Mark → ConjunctiveError G) : Laminar (catalogue (collation tip E)) := by
  refine (laminar_catalogue_of_rows (collation tip E)).mpr fun m n i hm hn => ?_
  rw [← error_clade tip E m, ← error_clade tip E n]
  exact T.nested (by rw [error_clade]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hm⟩)
    (by rw [error_clade]; exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn⟩)

/-- A hypothetical single innovation at a specified vertex has a consistent
transmission history on any ranked graph. -/
noncomputable def descendantError (G : RankedDAG Witness) (a : Witness) : ConjunctiveError G := by
  classical
  refine ⟨a, fun w => decide (G.Reach a w), decide_eq_true .refl, ?_, ?_⟩
  · intro p q hp pq
    exact decide_eq_true ((of_decide_eq_true hp).tail pq)
  · intro w hw ne
    obtain ⟨p, ap, pw⟩ := (of_decide_eq_true hw).cases_tail.resolve_left ne
    exact ⟨p, decide_eq_true ap, pw⟩

/-- Sufficiency of laminarity: every nonempty observed row is realized by a
single innovation on the reconstructed tree, and that tree meets the sampling
and marking hypotheses of the recovery theorems. -/
theorem realize_laminar [Nonempty Tip] (table : Mark → Tip → Bool)
    (seen : ∀ m, ∃ i, table m i = true) (lam : Laminar (catalogue table)) :
    let G := clusterDAG (catalogue table)
    ∃ (T : Stemma G) (tip : Tip → {A // A ∈ catalogue table}) (E : Mark → ConjunctiveError G),
      Resolved G tip ∧ Marked T tip E ∧ collation tip E = table := by
  let F := catalogue table
  let G := clusterDAG F
  have top : Finset.univ ∈ F := mem_catalogue.mpr (Or.inl rfl)
  have tips (i : Tip) : {i} ∈ F := mem_catalogue.mpr (Or.inr (Or.inl ⟨i, rfl⟩))
  let tip (i : Tip) : {A // A ∈ F} := ⟨{i}, tips i⟩
  let origin (m : Mark) : {A // A ∈ F} :=
    ⟨Finset.univ.filter (fun i => table m i = true), mem_catalogue.mpr (Or.inr (Or.inr ⟨m, rfl⟩))⟩
  let E (m : Mark) := descendantError G (origin m)
  have represented (A : Finset Tip) (h : A ∈ F) : A.Nonempty := by
    rcases mem_catalogue.mp h with rfl | ⟨i, rfl⟩ | ⟨m, rfl⟩
    · exact Finset.univ_nonempty
    · exact Finset.singleton_nonempty _
    · obtain ⟨i, hi⟩ := seen m
      exact ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
  obtain ⟨T⟩ := (cluster_stemma_iff top tips represented).2 lam
  have label (A : {A // A ∈ F}) : clade G tip A = A.val := by
    ext i
    exact mem_clade.trans (cluster_reach_iff.trans Finset.singleton_subset_iff)
  refine ⟨T, tip, E, ⟨fun i => label (tip i), fun a => label a ▸ represented _ a.property, ?_⟩,
    ?_, ?_⟩
  · intro a b e
    rw [label, label]
    exact (Finset.ssubset_iff_of_subset e.le).mp e.lt
  · intro a
    rcases mem_catalogue.mp a.property with h | ⟨i, h⟩ | ⟨m, h⟩
    · have root := cluster_reach_iff.mp (T.rooted ⟨_, top⟩)
      exact Or.inl (Subtype.ext (h.trans (le_antisymm root (Finset.subset_univ _))))
    · exact Or.inr (Or.inl ⟨i, Subtype.ext h⟩)
    · exact Or.inr (Or.inr ⟨m, Subtype.ext h⟩)
  · funext m i
    apply Bool.eq_iff_iff.mpr
    rw [(show collation tip E m i = true ↔ G.Reach (origin m) (tip i) from (E m).carries_iff _)]
    change (clusterDAG F).Reach (origin m) (tip i) ↔ _
    rw [cluster_reach_iff]
    change {i} ⊆ Finset.univ.filter (fun j => table m j = true) ↔ _
    simp only [Finset.singleton_subset_iff, Finset.mem_filter, Finset.mem_univ, true_and]

end Clades

namespace MixedCopy

/-! Two exemplars introduce one innovation apiece. Copies zero and two preserve
private readings. Copy one is the sole possible point of horizontal transfer. -/

inductive Node where
  | source | exemplar (side : Bool) | copy (index : Fin 3)
  deriving DecidableEq, Fintype

def supplies (donors : Finset Bool) (side : Bool) (i : Fin 3) : Bool :=
  if i = 1 then decide (side ∈ donors) else decide (side = decide (i = 2))

def link (donors : Finset Bool) : Node → Node → Bool
  | .source, .exemplar _ => true
  | .exemplar s, .copy i => supplies donors s i
  | _, _ => false

def level : Node → ℕ
  | .source => 0
  | .exemplar _ => 1
  | .copy _ => 2

def network (donors : Finset Bool) : RankedDAG Node where
  edges p q := link donors p q = true
  rank := level
  rank_lt := by intro p q; cases p <;> cases q <;> simp [link, level]

def reading (donors : Finset Bool) (side : Bool) : Node → Bool
  | .source => false
  | .exemplar s => decide (s = side)
  | .copy i => supplies donors side i

def error (donors : Finset Bool) (side : Bool) : ConjunctiveError (network donors) where
  origin := .exemplar side
  carries := reading donors side
  introduced := by simp [reading]
  inherited := by
    change ∀ ⦃p q⦄, reading donors side p = true → link donors p q = true → reading donors side q = true
    revert donors side
    decide
  traced := by
    change ∀ w, reading donors side w = true → w ≠ .exemplar side →
      ∃ p, reading donors side p = true ∧ link donors p w = true
    revert donors side
    decide

def vertical (side : Bool) : Stemma (network {side}) where
  root := .source
  rooted w := by
    cases w with
    | source => exact .refl
    | exemplar s => exact .single rfl
    | copy i =>
      let s := if i = 1 then side else decide (i = 2)
      exact (ReflTransGen.single (show (network {side}).edges .source (.exemplar s) from rfl)).tail
        (by change supplies {side} s i = true; simp [s, supplies]; split <;> simp_all)
  oneParent := by
    change ∀ {a b w}, link {side} a w = true → link {side} b w = true → a = b
    revert side
    decide

/-- Each of two distinct primary-copy trees yields exactly the same network by
adding the other exemplar's transfer into copy one. Every other edge is fixed. -/
theorem ambiguous_primary_parent :
    (network {false}).edges ≠ (network {true}).edges ∧
      ∀ side : Bool, Nonempty (Stemma (network {side})) ∧
        ∀ a b, (network Finset.univ).edges a b ↔
          (network {side}).edges a b ∨ (a = .exemplar (!side) ∧ b = .copy 1) := by
  constructor
  · intro eq
    have edge : (network {false}).edges (.exemplar false) (.copy 1) := rfl
    rw [eq] at edge
    exact Bool.noConfusion edge
  · intro side
    refine ⟨⟨vertical side⟩, ?_⟩
    change ∀ a b, link Finset.univ a b = true ↔
      link {side} a b = true ∨ (a = .exemplar (!side) ∧ b = .copy 1)
    revert side
    decide

/-- Both innovations are genuine in the mixed graph. Their observed supports
cross at copy one, so even a tree on a different set of ancestors cannot fit them. -/
theorem mixed_table_excludes_stemma {W : Type*} {G : RankedDAG W} (T : Stemma G)
    (tip : Fin 3 → W) (E : Bool → ConjunctiveError G) :
    collation tip E ≠ collation Node.copy (error Finset.univ) := by
  intro same
  have lam := laminar_of_stemma T tip E
  rw [same] at lam
  let table := collation Node.copy (error Finset.univ)
  have left : ({0, 1} : Finset (Fin 3)) ∈ catalogue table :=
    mem_catalogue.mpr (Or.inr (Or.inr ⟨false, by decide⟩))
  have right : ({1, 2} : Finset (Fin 3)) ∈ catalogue table :=
    mem_catalogue.mpr (Or.inr (Or.inr ⟨true, by decide⟩))
  exact (by decide : ¬ (({0, 1} : Finset (Fin 3)) ⊆ {1, 2} ∨
    ({1, 2} : Finset (Fin 3)) ⊆ {0, 1})) (lam _ left _ right 1 (by decide) (by decide))

/-- If only the left innovation is collated, the extra transfer from the right
is invisible at all three tips. A laminar table can therefore mask mixing. -/
theorem undetected_transfer :
    collation Node.copy (fun _ : Unit => error Finset.univ false) =
      collation Node.copy (fun _ : Unit => error {false} false) ∧
    (network Finset.univ).edges (.exemplar true) (.copy 1) ∧
      ¬ (network {false}).edges (.exemplar true) (.copy 1) := by
  refine ⟨?_, rfl, Bool.noConfusion⟩
  funext m i
  fin_cases i <;> rfl

/-- A marked, nontrivial pure sample reconstructs a lost branching exemplar
for copies zero and one. Omitting all informative rows would hide this clade. -/
theorem sampled_fork_recovers :
    let table := collation Node.copy (error {false})
    ancestralCluster (catalogue table) {0, 1} = {0, 1} ∧
      ancestralCluster (catalogue (fun (_ : Empty) (_ : Fin 3) => false)) {0, 1} = Finset.univ ∧
      Laminar (catalogue table) := by
  exact ⟨by decide, by decide, laminar_of_stemma (vertical false) Node.copy (error {false})⟩

end MixedCopy

/-! ## Contents, use and explicit recognition -/

inductive ReadingUse where
  | liturgical | devotional
  deriving DecidableEq

instance : Fintype ReadingUse where
  elems := {.liturgical, .devotional}
  complete u := by cases u <;> decide

/-- Contents follow the order in a bound volume. Readings and explicit lists are
attributed to a scribe or community. Absence from a list means absence of an
explicit attestation in this record. -/
structure CodexRecord (Work Agent : Type) where
  contents : List Work
  readings : Agent → ReadingUse → Finset Work
  listed : Agent → Finset Work

namespace CodexRecord

variable {Work Agent : Type}

/-- Fixing the entire volume and every recorded use leaves a distinct completion
for each possible collection of attributed lists. -/
def completions (volume : List Work) (usage : Agent → ReadingUse → Finset Work) :
    {D : CodexRecord Work Agent // D.contents = volume ∧ D.readings = usage} ≃
      (Agent → Finset Work) where
  toFun D := D.val.listed
  invFun lists := ⟨⟨volume, usage, lists⟩, rfl, rfl⟩
  left_inv := by rintro ⟨⟨_, _, _⟩, rfl, rfl⟩; rfl
  right_inv _ := rfl

theorem count_completions [Fintype Work] [Fintype Agent] (volume : List Work)
    (usage : Agent → ReadingUse → Finset Work) :
    Nat.card {D : CodexRecord Work Agent // D.contents = volume ∧ D.readings = usage} =
      2 ^ (Fintype.card Work * Fintype.card Agent) := by
  classical
  rw [Nat.card_congr (completions volume usage), Nat.card_eq_fintype_card]
  simp [pow_mul]

open DDF.Extensions.HermeneuticsAndGenreTyping DDF.Reality.LayeredCategories CategoryTheory

/-- Read an attributed declaration on a dated surface, keeping its subject and
the identity of the attesting agent. -/
def recognitionLanguage (D : CodexRecord Work Agent) : InterpretedLanguage Agent :=
  readingLanguage (fun a (_ : Unit) (s : Surface Work) => s.subject ∈ D.listed a)

/-- Keeping every token fixed transports its canonical interpretation precisely
when every agent's explicit list agrees. -/
theorem recognition_lift_iff (D D' : CodexRecord Work Agent) :
    (∃ f : D.recognitionLanguage ⟶ D'.recognitionLanguage, (meaningToSyntax Agent).map f = 𝟙 _) ↔
      D.listed = D'.listed := by
  refine ((semanticLayer Agent).lift_iff (X := D.recognitionLanguage)
    (Y := D'.recognitionLanguage) (𝟙 _)).trans ?_
  constructor
  · intro h
    funext a
    ext w
    exact (h a ((), ⟨0, w, w⟩)).symm
  · intro same a t
    change t.2.subject ∈ D'.listed a ↔ t.2.subject ∈ D.listed a
    rw [same]

inductive Attestor where
  | scribe | community
  deriving DecidableEq

instance : Fintype Attestor where
  elems := {.scribe, .community}
  complete a := by cases a <;> decide

/-- Work zero is bound only. Work one is read in the community's liturgy and
in private devotion. Work two is explicitly listed by both attestors. -/
def specimen (scribeListsOne : Bool) : CodexRecord (Fin 3) Attestor where
  contents := [0, 1, 2]
  readings a use := match a, use with
    | .community, .liturgical | .scribe, .devotional => {1, 2}
    | _, _ => ∅
  listed a := if a = .scribe ∧ scribeListsOne = true then {1, 2} else {2}

/-- Identical physical and use records permit opposite scribal attestations
even for a work read both ways. The community's own list stays distinguishable. -/
theorem inclusion_and_use_countermodels :
    (specimen false).contents = (specimen true).contents ∧
    (specimen false).readings = (specimen true).readings ∧
    0 ∈ (specimen false).contents ∧ (∀ a u, 0 ∉ (specimen false).readings a u) ∧
    1 ∈ (specimen false).contents ∧ 1 ∈ (specimen false).readings .community .liturgical ∧
    1 ∈ (specimen false).readings .scribe .devotional ∧
    (∀ a, 1 ∉ (specimen false).listed a) ∧
    1 ∈ (specimen true).listed .scribe ∧ 1 ∉ (specimen true).listed .community ∧
    (∀ a, 2 ∈ (specimen false).listed a) ∧
    ¬ (∃ f : (specimen false).recognitionLanguage ⟶ (specimen true).recognitionLanguage,
      (meaningToSyntax Attestor).map f = 𝟙 _) := by
  rw [recognition_lift_iff]
  exact ⟨rfl, rfl, by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, fun h => (by decide :
      (specimen false).listed .scribe ≠ (specimen true).listed .scribe) (congrFun h _)⟩

end CodexRecord

/-! ## Instruments and conciliar jurisdiction -/

inductive Instrument where
  | imperialEdict | localEdict | disputedSupplement | conciliarAct
  deriving DecidableEq

instance : Fintype Instrument where
  elems := {.imperialEdict, .localEdict, .disputedSupplement, .conciliarAct}
  complete k := by cases k <;> decide

/-- Each entry records works covered by an instrument in a given jurisdiction.
The target query is binding *conciliar* attestation in that jurisdiction. -/
abbrev Dossier (Jurisdiction Work : Type*) := Instrument → Jurisdiction → Finset Work

namespace Dossier

variable {J W K : Type*} [DecidableEq W] [DecidableEq K]

/-- An index pools entries filed under the same code as a formal conciliar act. -/
def attributed (D : Dossier J W) (code : Instrument → K) (j : J) : Finset W :=
  (Finset.univ.filter fun k => code k = code .conciliarAct).biUnion fun k => D k j

theorem mem_attributed {D : Dossier J W} {code : Instrument → K} {j : J} {w : W} :
    w ∈ attributed D code j ↔ ∃ k, code k = code .conciliarAct ∧ w ∈ D k j := by
  simp [attributed]

/-- A merger changes the binding list exactly when another instrument supplies
a work lacking independent conciliar attestation in the same jurisdiction. -/
theorem alters_binding_iff (D : Dossier J W) (code : Instrument → K) (j : J) :
    attributed D code j ≠ D .conciliarAct j ↔
      ∃ k, k ≠ .conciliarAct ∧ code k = code .conciliarAct ∧ ∃ w ∈ D k j, w ∉ D .conciliarAct j := by
  have incl : D .conciliarAct j ⊆ attributed D code j :=
    fun _ hw => mem_attributed.mpr ⟨_, rfl, hw⟩
  constructor
  · intro ne
    obtain ⟨w, hw, missing⟩ := (Finset.ssubset_iff_of_subset incl).mp
      (Finset.ssubset_iff_subset_ne.mpr ⟨incl, Ne.symm ne⟩)
    obtain ⟨k, eq, hk⟩ := mem_attributed.mp hw
    exact ⟨k, fun h => missing (h ▸ hk), eq, w, hk, missing⟩
  · rintro ⟨k, _, eq, w, hw, missing⟩ same
    exact missing (same ▸ mem_attributed.mpr ⟨k, eq, hw⟩)

/-- Universal fidelity of the binding query requires and suffices to isolate
the conciliar code. Two other instruments may share a code for this query. -/
theorem faithful_for_all_iff [Nonempty J] [Nonempty W] (code : Instrument → K) :
    (∀ (D : Dossier J W) (j : J), attributed D code j = D .conciliarAct j) ↔
      ∀ k, code k = code .conciliarAct → k = .conciliarAct := by
  constructor
  · intro allD k same
    by_contra ne
    obtain ⟨j⟩ := ‹Nonempty J›
    obtain ⟨w⟩ := ‹Nonempty W›
    let D : Dossier J W := fun i _ => if i = k then {w} else ∅
    exact ((alters_binding_iff D code j).2
      ⟨k, ne, same, w, by simp [D], by simp [D, Ne.symm ne]⟩) (allD D j)
  · intro isolated D j
    ext w
    exact mem_attributed.trans ⟨fun ⟨k, eq, hw⟩ => isolated k eq ▸ hw,
      fun hw => ⟨_, rfl, hw⟩⟩

/-- The supplement overlaps the act at work zero. Its work one is independently
enacted only in the second jurisdiction. Both kinds of edict have separate entries. -/
def register : Dossier Bool (Fin 4)
  | .imperialEdict, _ => {2}
  | .localEdict, _ => {3}
  | .disputedSupplement, _ => {0, 1}
  | .conciliarAct, false => {0}
  | .conciliarAct, true => {0, 1}

def appendSupplement : Instrument → Instrument
  | .disputedSupplement => .conciliarAct
  | k => k

theorem jurisdictional_countermodel :
    attributed register appendSupplement false \ register .conciliarAct false = {1} ∧
    attributed register appendSupplement true = register .conciliarAct true ∧
    attributed register (fun _ => ()) false \ register .conciliarAct false = {1, 2, 3} ∧
    (∀ j, attributed register (fun k => decide (k = .conciliarAct)) j = register .conciliarAct j) := by
  decide

end Dossier

end DDF.History.CanonFormationAndTextualTransmission
