import DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

/-!
# The connected and unrestricted minima differ by at most one

Adjoining a fresh global bottom makes the old bottom an interior point.
The old top stays fixed. The new interior therefore has a minimum.
Both original interiors must be connected if the two extensions are dual.
-/

namespace DDF.Explorations.ThreeProblems.DeckAll

open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open DDF.UnifiedReality.CombinatoricsAndGraphs.ConnectedFiveInvariantCausalDecks

set_option maxHeartbeats 900000
variable {n : ℕ}

private def extRel (A : BoundedCausalSet (Fin n)) (x y : Fin (n + 1)) : Prop :=
  Fin.cases (y ≠ 0) (fun i => Fin.cases False (A.before i) y) x

private def extend (A : BoundedCausalSet (Fin n)) : BoundedCausalSet (Fin (n + 1)) where
  before := extRel A
  irrefl x := by
    cases x using Fin.cases with
    | zero => exact fun h => h rfl
    | succ i => exact A.irrefl i
  trans := by
    intro x y z
    cases x using Fin.cases <;> cases y using Fin.cases <;> cases z using Fin.cases <;>
      simp [extRel]
    exact fun h h' => A.trans h h'
  finiteDiamond _ _ := Set.toFinite _
  bot := 0
  top := A.top.succ
  bot_before _ h := h
  before_top x h := by
    cases x using Fin.cases with
    | zero => exact Fin.succ_ne_zero _
    | succ i => exact A.before_top i (fun hi => h (congrArg Fin.succ hi))

private instance decExtend (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] :
    DecidableRel (extend A).before := by
  intro x y
  cases x using Fin.cases <;> cases y using Fin.cases <;>
    simp only [extend, extRel, Fin.cases_zero, Fin.cases_succ] <;> infer_instance

@[simp] private lemma ext_zero (A : BoundedCausalSet (Fin n)) (x : Fin (n + 1)) :
    (extend A).before 0 x ↔ x ≠ 0 := Iff.rfl

@[simp] private lemma ext_to_zero (A : BoundedCausalSet (Fin n)) (x : Fin (n + 1)) :
    ¬ (extend A).before x 0 := by
  cases x using Fin.cases <;> simp [extend, extRel]

@[simp] private lemma ext_succ (A : BoundedCausalSet (Fin n)) (x y : Fin n) :
    (extend A).before x.succ y.succ ↔ A.before x y := Iff.rfl

private lemma cards_map {α β : Type} (f : α → β) (l : List α) (k : ℕ) :
    (l.map f).sublistsLen k = (l.sublistsLen k).map (List.map f) := by
  induction l generalizing k with
  | nil => cases k <;> simp
  | cons x l ih =>
    cases k with
    | zero => simp
    | succ j =>
      simp only [List.map_cons, List.sublistsLen_succ_cons, ih, List.map_append, List.map_map]
      rfl

private lemma cards_succ (n k : ℕ) :
    eventCards (n + 1) (k + 1) =
      (eventCards n (k + 1)).map (List.map Fin.succ) ++
      (eventCards n k).map (fun l => 0 :: l.map Fin.succ) := by
  simp only [eventCards, List.finRange_succ, List.sublistsLen_succ_cons, cards_map,
    List.map_map, Function.comp_def]

private def lower (l : List (Fin (n + 1))) : List (Fin n) :=
  l.filterMap (Fin.cases none some)

@[simp] private lemma lower_map (l : List (Fin n)) : lower (l.map Fin.succ) = l := by
  induction l <;> simp_all [lower]

@[simp] private lemma lower_cons (l : List (Fin (n + 1))) : lower (0 :: l) = lower l := by
  rfl

private def liftRaw (f g : List (Fin n) → List (Fin n)) (l : List (Fin (n + 1))) :=
  if 0 ∈ l then 0 :: (g (lower l)).map Fin.succ else (f (lower l)).map Fin.succ

private def lift (f g : List (Fin n) → List (Fin n)) (l : List (Fin (n + 1))) :=
  if (liftRaw f g l).Perm l then liftRaw f g l else l

private lemma lift_perm (f g : List (Fin n) → List (Fin n)) (l : List (Fin (n + 1))) :
    (lift f g l).Perm l := by
  unfold lift
  split <;> simp_all

private lemma lift_map (f g : List (Fin n) → List (Fin n)) (hf : ∀ l, (f l).Perm l)
    (l : List (Fin n)) : lift f g (l.map Fin.succ) = (f l).map Fin.succ := by
  have h : liftRaw f g (l.map Fin.succ) = (f l).map Fin.succ := by simp [liftRaw]
  rw [lift, h, ite_eq_left ((hf l).map Fin.succ)]

private lemma lift_cons (f g : List (Fin n) → List (Fin n)) (hg : ∀ l, (g l).Perm l)
    (l : List (Fin n)) : lift f g (0 :: l.map Fin.succ) = 0 :: (g l).map Fin.succ := by
  have h : liftRaw f g (0 :: l.map Fin.succ) = 0 :: (g l).map Fin.succ := by simp [liftRaw]
  rw [lift, h, ite_eq_left (((hg l).map Fin.succ).cons 0)]

private def addRow (M : List (List Bool)) :=
  (false :: M.map (fun _ => true)) :: M.map (List.cons false)

private lemma matrix_map (A : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    (l : List (Fin n)) :
    cardMatrix (extend A).before (l.map Fin.succ) = cardMatrix A.before l := by
  simp [cardMatrix, Function.comp_def]

private lemma matrix_cons (A : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    (l : List (Fin n)) :
    cardMatrix (extend A).before (0 :: l.map Fin.succ) = addRow (cardMatrix A.before l) := by
  simp [cardMatrix, addRow, Function.comp_def]

private lemma deck_extend (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    [DecidableRel B.before] (k : ℕ)
    (h : SameDeck A.before B.before (k + 1)) (h' : SameDeck A.before B.before k) :
    SameDeck (extend A).before (extend B).before (k + 1) := by
  obtain ⟨fa, fb, hfa, hfb, hm⟩ := h
  obtain ⟨ga, gb, hga, hgb, hn⟩ := h'
  refine ⟨lift fa ga, lift fb gb, lift_perm _ _, lift_perm _ _, ?_⟩
  simp only [cards_succ, List.map_append, List.map_map, Function.comp_def, lift_map _ _ hfa,
    lift_map _ _ hfb, lift_cons _ _ hga, lift_cons _ _ hgb, matrix_map, matrix_cons]
  simpa only [List.map_map, Function.comp_def] using hm.append (hn.map addRow)

private lemma all_decks_extend (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    [DecidableRel B.before] {k : ℕ}
    (h : ∀ i : Fin (k + 1), SameDeck A.before B.before i) :
    ∀ i : Fin (k + 1), SameDeck (extend A).before (extend B).before i := by
  rintro ⟨_ | j, hj⟩
  · refine ⟨id, id, fun _ => .refl _, fun _ => .refl _, ?_⟩
    simp [eventCards, cardMatrix]
  · exact deck_extend A B j (h ⟨j + 1, hj⟩) (h ⟨j, by omega⟩)

/-! ## The four global histograms -/

private lemma chain_tail_avoids (A : BoundedCausalSet (Fin n)) (x : Fin (n+1))
    (xs : List (Fin (n+1))) (hc : (x :: xs).IsChain (extend A).before) : 0 ∉ xs := by
  let _ : Trans (extend A).before (extend A).before (extend A).before :=
    ⟨fun h h' => (extend A).trans h h'⟩
  exact fun h => ext_to_zero A x ((List.pairwise_cons.mp hc.pairwise).1 0 h)

private lemma exists_list_map (l : List (Fin (n+1))) (h : 0 ∉ l) :
    ∃ w : List (Fin n), w.map Fin.succ = l := by
  induction l with
  | nil => exact ⟨[], rfl⟩
  | cons a l ih =>
    have ha : a ≠ 0 := by rintro rfl; simp at h
    obtain ⟨x, rfl⟩ := Fin.exists_succ_eq_of_ne_zero ha
    obtain ⟨w, rfl⟩ := ih (fun hl => h (List.mem_cons_of_mem _ hl))
    exact ⟨x :: w, rfl⟩

private lemma chains_extend (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] (k : ℕ) :
    chainHistogram (extend A).before (k + 1) =
      chainHistogram A.before (k + 1) + chainHistogram A.before k := by
  let f := List.map (@Fin.succ n)
  let g := fun w => 0 :: f w
  have hf : Function.Injective f := List.map_injective_iff.mpr (Fin.succ_injective _)
  have hg : Function.Injective g := fun _ _ he => hf (List.cons.inj he).2
  have map_iff (w : List (Fin n)) (j : ℕ) :
      f w ∈ chainWords (extend A).before j ↔ w ∈ chainWords A.before j := by
    rw [mem_chainWords, mem_chainWords, List.length_map, List.isChain_map]
    rfl
  have cons_iff (w : List (Fin n)) :
      g w ∈ chainWords (extend A).before (k+1) ↔ w ∈ chainWords A.before k := by
    rw [mem_chainWords, mem_chainWords]
    have hh : ∀ y ∈ (f w).head?, (extend A).before 0 y := by cases w <;> simp [f]
    unfold g
    rw [List.length_cons, Nat.succ.injEq, List.isChain_cons, and_iff_right hh,
      List.length_map, List.isChain_map]
    rfl
  have hwords : chainWords (extend A).before (k + 1) =
      (chainWords A.before (k + 1)).image f ∪ (chainWords A.before k).image g := by
    ext l
    rw [Finset.mem_union, Finset.mem_image, Finset.mem_image]
    constructor
    · intro h
      by_cases h0 : 0 ∈ l
      · cases l with
        | nil => simp at h0
        | cons x xs =>
          have hn := chain_tail_avoids A x xs ((mem_chainWords _ _ _).mp h).2
          have hx := (List.mem_cons.mp h0).resolve_right hn
          subst x
          obtain ⟨w, rfl⟩ := exists_list_map xs hn
          exact Or.inr ⟨w, (cons_iff w).mp h, rfl⟩
      · obtain ⟨w, rfl⟩ := exists_list_map l h0
        exact Or.inl ⟨w, (map_iff w _).mp h, rfl⟩
    · rintro (⟨w, hw, rfl⟩ | ⟨w, hw, rfl⟩)
      · exact (map_iff w _).mpr hw
      · exact (cons_iff w).mpr hw
  have hdis : Disjoint ((chainWords A.before (k + 1)).image f)
      ((chainWords A.before k).image g) := by
    apply Finset.disjoint_left.mpr
    intro l hl hr
    obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hl
    obtain ⟨v, _, h⟩ := Finset.mem_image.mp hr
    have h0 : 0 ∈ f w := h ▸ (show 0 ∈ g v by simp [g])
    simp [f] at h0
  unfold chainHistogram
  rw [hwords, Finset.card_union_of_disjoint hdis, Finset.card_image_of_injective _ hf,
    Finset.card_image_of_injective _ hg]

private lemma anti_one (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] :
    antichainHistogram A.before 1 = n := by
  unfold antichainHistogram
  rw [Finset.powersetCard_one, Finset.filter_map]
  simp [Function.comp_def,
    DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain, A.irrefl]

private lemma anti_extend (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] (k : ℕ)
    (hk : k ≠ 1) :
    antichainHistogram (extend A).before k = antichainHistogram A.before k := by
  let f : Fin n ↪ Fin (n+1) := ⟨Fin.succ, Fin.succ_injective _⟩
  have good (s : Finset (Fin n)) : DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain (extend A).before (s.map f) ↔
      DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain A.before s := by
    simp [DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants.IsAntichain, f]
  symm
  unfold antichainHistogram
  refine Finset.card_bij (fun s _ => s.map f) ?_
    (fun _ _ _ _ h => Finset.map_injective _ h) ?_
  · intro s hs
    simpa only [Finset.mem_filter, Finset.mem_powersetCard_univ, Finset.card_map, good] using hs
  · intro t ht
    obtain ⟨hcard, ha⟩ := Finset.mem_filter.mp ht
    rw [Finset.mem_powersetCard_univ] at hcard
    have hzero : 0 ∉ t := by
      intro h0
      have he : t = {0} := by
        ext x
        rw [Finset.mem_singleton]
        exact ⟨fun hx => Classical.byContradiction fun hne => ha 0 h0 x hx hne, fun h => h.symm ▸ h0⟩
      simp [he] at hcard
      exact hk hcard.symm
    let s := Finset.univ.filter fun i : Fin n => i.succ ∈ t
    have heq : s.map f = t := by
      ext x
      cases x using Fin.cases <;> simp [s, f, hzero]
    refine ⟨s, ?_, heq⟩
    rw [← heq] at ha hcard
    exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard_univ.mpr
      ((Finset.card_map f).symm.trans hcard), (good s).mp ha⟩

private lemma profile_extend (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] :
    degreeProfile (extend A).before =
      (n, 0) ::ₘ (degreeProfile A.before).map (fun p => (p.1, p.2 + 1)) := by
  have hz : outDeg (extend A).before 0 = n := by
    rw [outDeg, Fin.card_filter_univ_succ]
    simp
  have hi : inDeg (extend A).before 0 = 0 := by
    simp [inDeg]
  have ho (x : Fin n) : outDeg (extend A).before x.succ = outDeg A.before x := by
    rw [outDeg, Fin.card_filter_univ_succ]
    simp [outDeg]
  have hin (x : Fin n) : inDeg (extend A).before x.succ = inDeg A.before x + 1 := by
    rw [inDeg, Fin.card_filter_univ_succ]
    simp [inDeg]
  unfold degreeProfile
  rw [Fin.univ_succ, Finset.cons_val, Multiset.map_cons, hz, hi, Finset.map_val,
    Multiset.map_map, Multiset.map_map]
  simp only [Function.comp_def, Function.Embedding.coeFn_mk, ho, hin]

private lemma intervals_extend (A : BoundedCausalSet (Fin n)) [DecidableRel A.before] (k : ℕ) :
    intervalAbundance (extend A).before k =
      (degreeProfile A.before).countP (fun p => p.2 = k) + intervalAbundance A.before k := by
  have h0 (x : Fin n) : (intervalPoints (extend A).before 0 x.succ).card =
      inDeg A.before x := by
    rw [intervalPoints, Fin.card_filter_univ_succ]
    simp [inDeg]
  have h1 (x y : Fin n) : (intervalPoints (extend A).before x.succ y.succ).card =
      (intervalPoints A.before x y).card := by
    rw [intervalPoints, Fin.card_filter_univ_succ]
    simp [intervalPoints]
  unfold intervalAbundance degreeProfile
  rw [Multiset.countP_map, ← Finset.filter_val, Finset.card_val]
  simp only [Finset.card_filter, Fintype.sum_prod_type, Fin.sum_univ_succ, ext_to_zero,
    ext_zero, ext_succ, h0, h1, ne_eq, Fin.succ_ne_zero, not_false_eq_true, true_and, false_and, ite_false,
    zero_add]

private lemma five_extend (A B : BoundedCausalSet (Fin n)) [DecidableRel A.before]
    [DecidableRel B.before] (h : SameFiveInvariants A B)
    (hd : SameDeck (extend A).before (extend B).before 3) :
    SameFiveInvariants (extend A) (extend B) := by
  obtain ⟨hc, hi, ha, hp, _⟩ := h
  refine ⟨?_, ?_, ?_, ?_, sameDeck_three_preserves_subposet3Count _ _ hd⟩
  · rintro (_ | j)
    · rfl
    · rw [chains_extend, chains_extend, hc, hc]
  · intro j
    rw [intervals_extend, intervals_extend, hp, hi]
  · intro j
    by_cases hj : j = 1
    · subst j
      rw [anti_one, anti_one]
    · rw [anti_extend A j hj, anti_extend B j hj, ha]
  · rw [profile_extend, profile_extend, hp]

/-! ## A central vertex and cancellation of the added point -/

private lemma connected_of_hub (A : BoundedCausalSet (Fin n)) (c : Fin n)
    (hc : IsInterior A c)
    (h : ∀ z, IsInterior A z → z ≠ c → A.before z c ∨ A.before c z) :
    InteriorConnected A := by
  refine ⟨⟨c, hc⟩, ?_⟩
  intro x y hx hy
  have h1 : Relation.ReflTransGen (interiorAdj A) x c := by
    by_cases he : x = c
    · subst x; exact .refl
    · exact .single ⟨hx, hc, h x hx he⟩
  by_cases he : y = c
  · subst y; exact h1
  · exact h1.tail ⟨hc, hy, (h y hy he).symm⟩

private lemma interior_point (A : BoundedCausalSet (Fin n)) (hn : 3 ≤ n) :
    ∃ z, IsInterior A z := by
  have hl : ({A.bot, A.top} : Finset (Fin n)).card < (Finset.univ : Finset (Fin n)).card := by
    have := Finset.card_insert_le A.bot ({A.top} : Finset (Fin n))
    rw [Finset.card_singleton] at this
    simpa using (show ({A.bot, A.top} : Finset (Fin n)).card < n by omega)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card hl
  exact ⟨z, by simpa [IsInterior] using hz⟩

private lemma bounds_ne (A : BoundedCausalSet (Fin n)) (hn : 3 ≤ n) :
    A.bot ≠ A.top := by
  obtain ⟨x, hx⟩ := interior_point A hn
  exact A.bot_ne_top_of_nontrivial ⟨x, hx.1⟩

private lemma extend_connected (A : BoundedCausalSet (Fin n)) (hn : 3 ≤ n) :
    InteriorConnected (extend A) := by
  refine connected_of_hub (extend A) A.bot.succ
    ⟨Fin.succ_ne_zero _, fun he => bounds_ne A hn (Fin.succ_inj.mp he)⟩ ?_
  intro z hz hne
  obtain ⟨x, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hz.1
  exact Or.inr (A.bot_before x (fun he => hne (congrArg Fin.succ he)))

private lemma cancel_iso (A B : BoundedCausalSet (Fin n))
    (e : (extend A).before ≃r (extend B).before) :
    Nonempty (A.before ≃r B.before) := by
  have hne (x : Fin n) : e x.succ ≠ 0 := by
    have he := e.map_rel_iff.mpr (show (extend A).before 0 x.succ from Fin.succ_ne_zero _)
    intro h
    rw [h] at he
    exact ext_to_zero _ _ he
  let f := fun x : Fin n => (e x.succ).pred (hne x)
  have he (x : Fin n) : (f x).succ = e x.succ := Fin.succ_pred _ _
  have hf : Function.Injective f := by
    intro x y h
    exact Fin.succ_inj.mp (e.injective (by rw [← he, ← he, h]))
  let g := Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨hf, rfl⟩)
  refine ⟨⟨g, ?_⟩⟩
  intro x y
  change B.before (f x) (f y) ↔ A.before x y
  rw [← ext_succ B, he, he, e.map_rel_iff, ext_succ]

private lemma connected_from_reversal (A B : BoundedCausalSet (Fin n)) (hn : 3 ≤ n)
    (e : Fin (n+1) ≃ Fin (n+1))
    (he : ∀ x y, (extend B).before (e y) (e x) ↔ (extend A).before x y) :
    InteriorConnected B := by
  have h0 : e 0 = B.top.succ := by
    apply (extend B).top_unique
    intro y hy
    obtain ⟨z, rfl⟩ := e.surjective y
    exact (he _ _).mpr (fun h => hy (congrArg e h))
  have hnz : e A.bot.succ ≠ 0 := by
    have hx := (he A.bot.succ A.top.succ).mpr (A.before_top _ (bounds_ne A hn))
    intro h
    rw [h] at hx
    exact ext_to_zero _ _ hx
  obtain ⟨c, hc⟩ := Fin.exists_succ_eq_of_ne_zero hnz
  have hct : c ≠ B.top := by
    intro h
    have hx : e A.bot.succ = e 0 := by rw [← hc, h, h0]
    exact Fin.succ_ne_zero _ (e.injective hx)
  have hmax (z : Fin n) (hzt : z ≠ B.top) (hzc : z ≠ c) : B.before z c := by
    obtain ⟨x, hx⟩ := e.surjective z.succ
    have hx0 : x ≠ 0 := by
      intro h
      rw [h, h0] at hx
      exact hzt (Fin.succ_inj.mp hx.symm)
    obtain ⟨w, rfl⟩ := Fin.exists_succ_eq_of_ne_zero hx0
    have hw : w ≠ A.bot := by
      intro h
      rw [h, ← hc] at hx
      exact hzc (Fin.succ_inj.mp hx.symm)
    rw [← ext_succ B, ← hx, hc, he, ext_succ]
    exact A.bot_before _ hw
  have hcb : c ≠ B.bot := by
    intro h
    obtain ⟨z, hz⟩ := interior_point B hn
    have hzc : z ≠ c := h ▸ hz.1
    have hzc' := hmax z hz.2 hzc
    rw [h] at hzc'
    exact B.asymm (B.bot_before z hz.1) hzc'
  exact connected_of_hub B c ⟨hcb, hct⟩ fun z hz hzc => Or.inl (hmax z hz.2 hzc)

private lemma both_connected_of_dual (A B : BoundedCausalSet (Fin n)) (hn : 3 ≤ n)
    (e : (extend A).before ≃r flipRel (extend B).before) :
    InteriorConnected A ∧ InteriorConnected B := by
  have he (x y) : (extend B).before (e y) (e x) ↔ (extend A).before x y := e.map_rel_iff
  refine ⟨connected_from_reversal B A hn e.toEquiv.symm ?_,
    connected_from_reversal A B hn e.toEquiv he⟩
  intro x y
  change (extend A).before (e.symm y) (e.symm x) ↔ (extend B).before x y
  simpa only [RelIso.apply_symm_apply] using (he (e.symm y) (e.symm x)).symm

/-- A witness on n events always gives a connected witness on n or n+1 events
when the directed three-deck is available. -/
theorem connected_on_same_or_next {k n : ℕ} (hk : 3 ≤ k) (h : n ∈ CollisionSizes k) :
    n ∈ ConnectedCollisionSizes k ∨ n + 1 ∈ ConnectedCollisionSizes k := by
  have hn : 3 ≤ n := by have := collisionSizes_ge_k_add_three k n h; omega
  obtain ⟨A, B, da, db, h5, hd, hne⟩ := h
  by_cases hc : InteriorConnected A ∧ InteriorConnected B
  · exact Or.inl ⟨A, B, da, db, h5, hd, hne, hc⟩
  have hd' := all_decks_extend A B hd
  refine Or.inr ⟨extend A, extend B, inferInstance, inferInstance,
    five_extend A B h5 (hd' ⟨3, by omega⟩), hd', ?_,
    extend_connected A hn, extend_connected B hn⟩
  intro hdual
  rcases hdual with hm | hm
  · exact hne (Or.inl (cancel_iso A B (Classical.choice hm)))
  · exact hc (both_connected_of_dual A B hn (Classical.choice hm))

/-- The interior connectedness requirement costs at most one event, uniformly in k. -/
theorem connected_gap_at_most_one (k : ℕ) :
    sInf (CollisionSizes k) ≤ sInf (ConnectedCollisionSizes k) ∧
      sInf (ConnectedCollisionSizes k) ≤ sInf (CollisionSizes k) + 1 := by
  have h := connected_five_invariant_causal_deck_linear_bounds
  refine ⟨(h.1 k).2.1, ?_⟩
  by_cases hk : 3 ≤ k
  · have hm : (CollisionSizes k).Nonempty := ⟨2 * k + 2, h.2.2.2.1 k hk⟩
    rcases connected_on_same_or_next hk (Nat.sInf_mem hm) with h0 | h1
    · exact (Nat.sInf_le h0).trans (Nat.le_succ _)
    · exact Nat.sInf_le h1
  · obtain ⟨_, hu, hc⟩ := h.2.1 k (by omega)
    omega

#print axioms connected_on_same_or_next
#print axioms connected_gap_at_most_one

end DDF.Explorations.ThreeProblems.DeckAll
