import DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-!
# Composition of non-FC families on disjoint ground sets

Above every nonempty first block put the entire second cube. Above the empty
first block put exactly the second family. The result is non-FC if and only if
both inputs are. The proof uses tests on just one distinguished slice of the
cube and so applies to arbitrary finite non-FC families, including mixed ranks.

Restricting to rank four gives a recurrence from any non-FC mixture of
triples and four-sets. No compatibility between the two certificates is needed.
-/

namespace FCDesign

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open Finset

variable {α β : Type} [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq β]

private def pairEquiv : (Finset α × Finset β) ≃ Finset (α ⊕ β) where
  toFun p := p.1.disjSum p.2
  invFun u := (u.toLeft,u.toRight)
  left_inv _ := by simp
  right_inv _ := Finset.toLeft_disjSum_toRight

omit [Fintype α] [Fintype β] in
private theorem join (p r : Finset α) (q s : Finset β) :
    p.disjSum q ∪ r.disjSum s = (p ∪ r).disjSum (q ∪ s) := by
  ext x
  cases x <;> simp

private def leftAt (B : Family (α ⊕ β)) (q : Finset β) : Family α :=
  univ.filter fun p => p.disjSum q ∈ B

private def rightAt (B : Family (α ⊕ β)) (p : Finset α) : Family β :=
  univ.filter fun q => p.disjSum q ∈ B

private theorem rowL (B : Family (α ⊕ β)) (x : α) :
    frequencyRow B (.inl x) = ∑ q, frequencyRow (leftAt B q) x := by
  change (∑ u ∈ B, if Sum.inl x ∈ u then (1 : ℤ) else -1) =
    ∑ q, ∑ p ∈ leftAt B q, if x ∈ p then (1 : ℤ) else -1
  rw [← Finset.sum_ite_mem_eq B, ← pairEquiv.sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
  simp [leftAt, Finset.sum_filter, pairEquiv]

private theorem rowR (B : Family (α ⊕ β)) (x : β) :
    frequencyRow B (.inr x) = ∑ p, frequencyRow (rightAt B p) x := by
  change (∑ u ∈ B, if Sum.inr x ∈ u then (1 : ℤ) else -1) =
    ∑ p, ∑ q ∈ rightAt B p, if x ∈ q then (1 : ℤ) else -1
  rw [← Finset.sum_ite_mem_eq B, ← pairEquiv.sum_comp, Fintype.sum_prod_type]
  simp [rightAt, Finset.sum_filter, pairEquiv]

private theorem balanced (x : α) : frequencyRow (univ : Family α) x = 0 := by
  open scoped symmDiff in
  let e : Finset α ≃ Finset α :=
    (show Function.Involutive (fun s : Finset α => s ∆ {x}) from
      fun _ => symmDiff_symmDiff_cancel_right ..).toPerm
  let f (p : Finset α) : ℤ := if x ∈ p then 1 else -1
  have flip (p : Finset α) : f (e p) = -f p := by
    by_cases h : x ∈ p <;> simp [f,e,Function.Involutive.toPerm,Finset.mem_symmDiff,h]
  have h := e.sum_comp f
  simp only [flip, Finset.sum_neg_distrib] at h
  change ∑ p, f p = 0
  omega

/-- The full cube above every nonempty first block, with the second family
as the fibre over the empty set. Empty generators act as the identity. -/
def compose (P : Family α) (T : Family β) : Family (α ⊕ β) :=
  univ.filter fun g => if g.toLeft = ∅ then g.toRight ∈ T else g.toLeft ∈ P

private def cylinder (β : Type) [Fintype β] [DecidableEq β] (A : Family α) :
    Family (α ⊕ β) := univ.filter fun u => u.toLeft ∈ A

private def shield (α : Type) [Fintype α] [DecidableEq α] (B : Family β) :
    Family (α ⊕ β) := univ.filter fun u => u.toLeft = ∅ → u.toRight ∈ B

private theorem cylinder_stable {P A : Family α} (T : Family β) (h : StableTest P A) :
    StableTest (compose P T) (cylinder β A) := by
  simp only [StableTest, cylinder, compose, mem_filter, mem_univ, true_and, toLeft_union]
  refine ⟨fun u hu v hv => h.1 _ hu _ hv, ?_⟩
  intro u hu g hg
  split_ifs at hg with e
  · simpa [e] using hu
  · exact h.2 _ hu _ hg

private theorem shield_stable {T B : Family β} (P : Family α) (h : StableTest T B) :
    StableTest (compose P T) (shield α B) := by
  simp only [StableTest, shield, compose, mem_filter, mem_univ, true_and,
    toLeft_union, toRight_union, union_eq_empty]
  constructor
  · rintro u hu v hv ⟨eu,ev⟩
    exact h.1 _ (hu eu) _ (hv ev)
  · rintro u hu g hg ⟨eu,eg⟩
    exact h.2 _ (hu eu) _ (by simpa [eg] using hg)

private theorem cylinder_left (A : Family α) (x : α) :
    frequencyRow (cylinder β A) (.inl x) =
      (Fintype.card (Finset β) : ℤ) * frequencyRow A x := by
  have h (q : Finset β) : leftAt (cylinder β A) q = A := by
    ext p
    simp [leftAt,cylinder]
  simp [rowL,h]

private theorem cylinder_right (A : Family α) (x : β) :
    frequencyRow (cylinder β A) (.inr x) = 0 := by
  rw [rowR]
  apply Finset.sum_eq_zero
  intro p _
  by_cases hp : p ∈ A
  · have e : rightAt (cylinder β A) p = univ := by
      ext q
      simp [rightAt,cylinder,hp]
    rw [e,balanced]
  · have e : rightAt (cylinder β A) p = ∅ := by
      ext q
      simp [rightAt,cylinder,hp]
    simp [e,frequencyRow]

private theorem shield_right (B : Family β) (x : β) :
    frequencyRow (shield α B) (.inr x) = frequencyRow B x := by
  rw [rowR, Finset.sum_eq_single_of_mem ∅ (mem_univ _)]
  · have e : rightAt (shield α B) ∅ = B := by
      ext q
      simp only [rightAt,shield,mem_filter,mem_univ,true_and,toLeft_disjSum,toRight_disjSum,
        true_implies]
    rw [e]
  · intro p _ hp
    have e : rightAt (shield α B) p = univ := by
      ext q
      simp [rightAt,shield,hp]
    rw [e,balanced]

/-- The first family forces all weights on its coordinates to vanish.
The remaining inequality on the empty slice is precisely the second test. -/
theorem nonFC_compose {P : Family α} {T : Family β}
    (hP : PoonenNonFC P) (hT : PoonenNonFC T) : PoonenNonFC (compose P T) := by
  rintro ⟨w,hw,pos,ok⟩
  have vanish (x : α) : w (.inl x) = 0 := by
    by_contra hx
    apply hP
    refine ⟨fun i => w (.inl i), fun i => hw _, ⟨x,lt_of_le_of_ne (hw _) (Ne.symm hx)⟩,?_⟩
    intro A hA
    have bound := ok _ (cylinder_stable T hA)
    rw [Fintype.sum_sum_type] at bound
    simp only [cylinder_left, cylinder_right, Int.cast_zero, mul_zero, Finset.sum_const_zero,
      add_zero, Int.cast_mul, Int.cast_natCast] at bound
    simp_rw [mul_left_comm (w _) (Fintype.card (Finset β) : ℝ)] at bound
    rw [← Finset.mul_sum] at bound
    exact nonneg_of_mul_nonneg_right bound (by positivity)
  apply hT
  refine ⟨fun j => w (.inr j),fun _ => hw _,?_,?_⟩
  · obtain ⟨x,hx⟩ := pos
    cases x with
    | inl i => simp [vanish] at hx
    | inr j => exact ⟨j,hx⟩
  · intro B hB
    have bound := ok _ (shield_stable P hB)
    rw [Fintype.sum_sum_type] at bound
    simpa only [vanish, zero_mul, Finset.sum_const_zero, zero_add, shield_right] using bound

private theorem test_left {P : Family α} {T : Family β}
    {B : Family (α ⊕ β)} (h : StableTest (compose P T) B) (q : Finset β) :
    StableTest P (leftAt B q) := by
  simp only [StableTest, leftAt, mem_filter, mem_univ, true_and]
  constructor
  · intro p hp r hr
    simpa [join] using h.1 _ hp _ hr
  · intro p hp r hr
    by_cases er : r = ∅
    · simpa [er] using hp
    have g : r.disjSum (∅ : Finset β) ∈ compose P T := by
      simp only [compose,mem_filter,mem_univ,true_and,toLeft_disjSum,toRight_disjSum,ite_eq_right er,hr]
    simpa only [join,union_empty] using h.2 _ hp _ g

private theorem test_right {P : Family α} {T : Family β}
    {B : Family (α ⊕ β)} (h : StableTest (compose P T) B) (p : Finset α) :
    StableTest T (rightAt B p) := by
  simp only [StableTest, rightAt, mem_filter, mem_univ, true_and]
  constructor
  · intro q hq s hs
    simpa [join] using h.1 _ hq _ hs
  · intro q hq s hs
    have g : (∅ : Finset α).disjSum s ∈ compose P T := by
      simp only [compose,mem_filter,mem_univ,true_and,toLeft_disjSum,toRight_disjSum]
      simpa using hs
    simpa only [join,union_empty] using h.2 _ hq _ g

private theorem sum_rows {γ κ : Type} [Fintype γ] [Fintype κ]
    [DecidableEq γ] {G : Family γ} {w : γ → ℝ} (ok : TestsNonnegative G w)
    (A : κ → Family γ) (st : ∀ d, StableTest G (A d)) :
    0 ≤ ∑ x, w x * ((∑ d, frequencyRow (A d) x : ℤ) : ℝ) := by
  push_cast
  simp_rw [Finset.mul_sum]
  rw [Finset.sum_comm]
  exact Finset.sum_nonneg fun d _ => ok _ (st d)

/-- Both directions refer to the original Poonen criterion. The backward
direction needs only the two test constructions above. For the forward
direction, each slice of an arbitrary stable test remains stable under the
corresponding pure generators. -/
theorem compose_iff (P : Family α) (T : Family β) :
    PoonenNonFC (compose P T) ↔ PoonenNonFC P ∧ PoonenNonFC T := by
  refine ⟨fun h => ⟨?_,?_⟩, fun h => nonFC_compose h.1 h.2⟩
  · rintro ⟨w,hw,⟨x,hx⟩,ok⟩
    apply h
    refine ⟨Sum.elim w (fun _ => 0), ?_, ⟨.inl x,hx⟩, ?_⟩
    · rintro (i|j)
      · exact hw i
      · exact le_rfl
    · intro B hB
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,add_zero,rowL]
      exact sum_rows ok _ (test_left hB)
  · rintro ⟨w,hw,⟨x,hx⟩,ok⟩
    apply h
    refine ⟨Sum.elim (fun _ => 0) w, ?_, ⟨.inr x,hx⟩, ?_⟩
    · rintro (i|j)
      · exact le_rfl
      · exact hw j
    · intro B hB
      rw [Fintype.sum_sum_type]
      simp only [Sum.elim_inl,Sum.elim_inr,zero_mul,Finset.sum_const_zero,zero_add,rowR]
      exact sum_rows ok _ (test_right hB)

private theorem restrict_nonFC {G H : Family α} (hG : PoonenNonFC G)
    (h : H ⊆ G) : PoonenNonFC H := by
  rintro ⟨w,hw,hp,ok⟩
  exact hG ⟨w,hw,hp,fun B hb => ok B ⟨hb.1,fun u hu g hg => hb.2 _ hu _ (h hg)⟩⟩

/-- Nonempty left projections are the only restrictions on mixed blocks.
In particular the mixed part need not contain a complete product. -/
theorem by_projection {P : Family α} {T : Family β} {G : Family (α ⊕ β)}
    (hP : PoonenNonFC P) (hT : PoonenNonFC T)
    (left : ∀ g ∈ G, g.toLeft ≠ ∅ → g.toLeft ∈ P)
    (right : ∀ g ∈ G, g.toLeft = ∅ → g.toRight ∈ T) : PoonenNonFC G := by
  apply restrict_nonFC (nonFC_compose hP hT)
  intro g hg
  simp only [compose,mem_filter,mem_univ,true_and]
  split_ifs with e
  · exact right _ hg e
  · exact left _ hg e

/-- Keep four-sets wholly in one factor and all products of a first-factor
triple with a point of the second factor. -/
def fourBlocks (A Q : Family α) (T : Family β) : Family (α ⊕ β) :=
  (((({∅} : Family α) ×ˢ T) ∪ (A ×ˢ powersetCard 1 univ)) ∪
    (Q ×ˢ ({∅} : Family β))).map pairEquiv.toEmbedding

omit [Fintype α] in
private theorem cases_four {A Q : Family α} {T : Family β}
    {g : Finset (α ⊕ β)} (hg : g ∈ fourBlocks A Q T) :
    (g.toLeft = ∅ ∧ g.toRight ∈ T) ∨
    (g.toLeft ∈ A ∧ g.toRight.card = 1) ∨ (g.toLeft ∈ Q ∧ g.toRight = ∅) := by
  obtain ⟨⟨p,q⟩,h,rfl⟩ := Finset.mem_map.mp hg
  simp only [mem_union,mem_product,mem_singleton,mem_powersetCard,subset_univ,true_and] at h
  change ((p.disjSum q).toLeft = ∅ ∧ (p.disjSum q).toRight ∈ T) ∨
    ((p.disjSum q).toLeft ∈ A ∧ (p.disjSum q).toRight.card = 1) ∨
    ((p.disjSum q).toLeft ∈ Q ∧ (p.disjSum q).toRight = ∅)
  simpa only [toLeft_disjSum,toRight_disjSum,or_assoc] using h

omit [Fintype α] in
theorem fourBlocks_card {A Q : Family α} (T : Family β)
    (hA : ∀ p ∈ A, p.card = 3) (hQ : FourUniform Q) :
    (fourBlocks A Q T).card = T.card + A.card * Fintype.card β + Q.card := by
  have h1 : Disjoint (({∅} : Family α) ×ˢ T) (A ×ˢ powersetCard 1 (univ : Finset β)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨p,q⟩ h k
    have e : p = ∅ := Finset.mem_singleton.mp (Finset.mem_product.mp h).1
    have c := hA p (Finset.mem_product.mp k).1
    simp [e] at c
  have h2 : Disjoint ((({∅} : Family α) ×ˢ T) ∪ (A ×ˢ powersetCard 1 univ))
      (Q ×ˢ ({∅} : Family β)) := by
    apply Finset.disjoint_left.mpr
    rintro ⟨p,q⟩ h k
    have c := hQ p (Finset.mem_product.mp k).1
    rcases Finset.mem_union.mp h with h | h
    · have e : p = ∅ := Finset.mem_singleton.mp (Finset.mem_product.mp h).1
      simp [e] at c
    · have d := hA p (Finset.mem_product.mp h).1
      omega
  rw [fourBlocks,card_map,card_union_of_disjoint h2,card_union_of_disjoint h1]
  simp [card_powersetCard]

theorem fourBlocks_spec {A Q : Family α} {T : Family β}
    (hA : ∀ p ∈ A, p.card = 3) (hQ : FourUniform Q) (hT : FourUniform T)
    (hP : PoonenNonFC (A ∪ Q)) (hn : PoonenNonFC T) :
    FourUniform (fourBlocks A Q T) ∧ PoonenNonFC (fourBlocks A Q T) := by
  constructor
  · intro g hg
    rw [← card_toLeft_add_card_toRight]
    rcases cases_four hg with ⟨e,t⟩ | ⟨a,s⟩ | ⟨q,e⟩
    · simp [e,hT _ t]
    · rw [hA _ a,s]
    · simp [hQ _ q,e]
  · apply by_projection hP hn
    · intro g hg he
      rcases cases_four hg with t | a | q
      · exact (he t.1).elim
      · exact mem_union_left _ a.1
      · exact mem_union_right _ q.1
    · intro g hg he
      rcases cases_four hg with t | a | q
      · exact t.2
      · have c := hA _ a.1
        simp [he] at c
      · have c := hQ _ q.1
        simp [he] at c

private def relabel (e : α ≃ β) (G : Family α) : Family β :=
  G.map e.finsetCongr.toEmbedding

private theorem relabel_nonFC (e : α ≃ β) {G : Family α} (h : PoonenNonFC G) :
    PoonenNonFC (relabel e G) := by
  rintro ⟨w,hw,⟨y,hy⟩,ok⟩
  apply h
  refine ⟨fun i => w (e i),fun _ => hw _, ⟨e.symm y,by simpa using hy⟩,?_⟩
  intro B hB
  have lift {U : Family α} (st : ∀ u ∈ B, ∀ v ∈ U, u ∪ v ∈ B)
      (u) (hu : u ∈ relabel e B) (v) (hv : v ∈ relabel e U) : u ∪ v ∈ relabel e B := by
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hu
    obtain ⟨q,hq,rfl⟩ := mem_map.mp hv
    exact mem_map.mpr ⟨p ∪ q,st p hp q hq,Finset.map_union ..⟩
  have bound := ok (relabel e B) ⟨lift hB.1,lift hB.2⟩
  rw [← e.sum_comp (fun j => w j * (frequencyRow (relabel e B) j : ℝ))] at bound
  have row (x : α) : frequencyRow (relabel e B) (e x) = frequencyRow B x := by
    change (∑ u ∈ relabel e B, if e x ∈ u then (1 : ℤ) else -1) =
      ∑ v ∈ B, if x ∈ v then (1 : ℤ) else -1
    simp [relabel]
  simpa only [row] using bound

private theorem deficient_iff {n : ℕ} (G : Family (Fin n)) :
    HasDeficientExtension G ↔ PoonenNonFC G := by
  rw [deficient_extension_iff_strict_separator,poonen_nonFC_iff_strict_separator]

/-- A mixed non-FC prefix with t triples and r four-sets adds t*n + r
four-blocks to any n-point witness. The prefix may have any finite size. -/
theorem mixed_recurrence {k : ℕ} (A Q : Family (Fin k)) (n : ℕ)
    (hA : ∀ p ∈ A, p.card = 3) (hQ : FourUniform Q)
    (hP : PoonenNonFC (A ∪ Q)) :
    fcFour n + A.card * n + Q.card ≤ fcFour (n+k) := by
  classical
  have pos : 0 < fcFour n := by unfold fcFour; omega
  have hlast : ¬ fcFour n ≤ fcFour n - 1 := by omega
  rw [fc_four_forcing_threshold] at hlast
  push Not at hlast
  obtain ⟨T,ht,hs,hn⟩ := hlast
  have sp := fourBlocks_spec hA hQ ht hP ((deficient_iff T).mp hn)
  let e : Fin k ⊕ Fin n ≃ Fin (n+k) := finSumFinEquiv.trans (finCongr (Nat.add_comm ..))
  let F := relabel e (fourBlocks A Q T)
  have hu : FourUniform F := by
    intro g hg
    obtain ⟨p,hp,rfl⟩ := mem_map.mp hg
    simpa using sp.1 p hp
  have hc : F.card = T.card + A.card * n + Q.card := by
    simpa [F,relabel] using fourBlocks_card T hA hQ
  have hd : HasDeficientExtension F := (deficient_iff _).mpr (relabel_nonFC e sp.2)
  have hle : ¬ fcFour (n+k) ≤ F.card :=
    fun b => (fc_four_forcing_threshold _ _).mp b F hu le_rfl hd
  omega

/-! Two prefixes whose triples meet in different patterns. -/

private def pointTest {k : ℕ} (G : Family (Fin k)) (i : Fin k) : Family (Fin k) :=
  univ.filter fun s => i ∉ s ∨ ∃ g ∈ G, i ∈ g ∧ g ⊆ s

private theorem point_stable {k : ℕ} (G : Family (Fin k)) (i : Fin k) :
    StableTest G (pointTest G i) := by
  have close (u) (hu : u ∈ pointTest G i) (v) (hv : v ∈ pointTest G i) :
      u ∪ v ∈ pointTest G i := by
    simp only [pointTest,mem_filter,mem_univ,true_and,mem_union,not_or] at hu hv ⊢
    rcases hu with hu | ⟨g,hg,hi,hgu⟩
    · rcases hv with hv | ⟨g,hg,hi,hgv⟩
      · exact Or.inl ⟨hu,hv⟩
      · exact Or.inr ⟨g,hg,hi,hgv.trans subset_union_right⟩
    · exact Or.inr ⟨g,hg,hi,hgu.trans subset_union_left⟩
  refine ⟨close,fun u hu g hg => close u hu g ?_⟩
  simp only [pointTest,mem_filter,mem_univ,true_and]
  by_cases hi : i ∈ g
  · exact Or.inr ⟨g,hg,hi,Subset.rfl⟩
  · exact Or.inl hi

private def tri5 : Family (Fin 5) := {{0,1,2},{0,3,4}}
private def quad5 : Family (Fin 5) := {{0,1,2,3},{0,1,2,4},{0,1,3,4}}
private def weight5 (i : Fin 5) : ℕ := ([76,40,35,34,34] : List ℕ)[i.val]?.getD 0

private def tri6 : Family (Fin 6) := {{0,1,2},{0,1,3},{2,4,5}}
private def quad6 : Family (Fin 6) := {{0,1,2,3},{0,1,2,5}}
private def weight6 (i : Fin 6) : ℕ := ([696,696,520,237,189,216] : List ℕ)[i.val]?.getD 0

set_option maxHeartbeats 4000000 in
private theorem pref5 : PoonenNonFC (tri5 ∪ quad5) := by
  apply strict_multiplier_excludes_poonen_weight _ (pointTest _) weight5 (point_stable _)
  have eq : ∀ x, ∑ i, (weight5 i : ℤ) * frequencyRow (pointTest (tri5 ∪ quad5) i) x = -4 :=
    by decide +kernel
  intro x
  rw [eq]
  decide

set_option maxHeartbeats 4000000 in
private theorem pref6 : PoonenNonFC (tri6 ∪ quad6) := by
  apply strict_multiplier_excludes_poonen_weight _ (pointTest _) weight6 (point_stable _)
  have eq : ∀ x, ∑ i, (weight6 i : ℤ) * frequencyRow (pointTest (tri6 ∪ quad6) i) x = -120 :=
    by decide +kernel
  intro x
  rw [eq]
  decide

/-- Two triples meeting in exactly one point can support three internal
four-sets. The five test inequalities all have exact margin -4. -/
theorem prepend_five (n : ℕ) : fcFour n + 2*n + 3 ≤ fcFour (n+5) := by
  have step := mixed_recurrence tri5 quad5 n (by decide +kernel)
    (by unfold FourUniform; decide +kernel) pref5
  rw [show tri5.card = 2 by decide +kernel, show quad5.card = 3 by decide +kernel] at step
  exact step

/-- The third triple meets exactly one of the two triples sharing a pair.
Each of the six coordinate margins equals -120. -/
theorem prepend_six (n : ℕ) : fcFour n + 3*n + 2 ≤ fcFour (n+6) := by
  have step := mixed_recurrence tri6 quad6 n (by decide +kernel)
    (by unfold FourUniform; decide +kernel) pref6
  rw [show tri6.card = 3 by decide +kernel, show quad6.card = 2 by decide +kernel] at step
  exact step

end FCDesign
