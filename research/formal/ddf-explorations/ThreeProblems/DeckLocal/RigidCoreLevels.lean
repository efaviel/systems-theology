import DeckLocal.RigidCoreRank

/-! A twin-free finite strict poset has at most two automorphisms on at most
five vertices. Predecessor counts give invariant antichains, and an
automorphism is determined by its action off any one such antichain. -/

namespace DeckLocal.RigidCore

open Finset

variable {I : Type*} [Fintype I]

private noncomputable def level (c : I → ℕ) (a : ℕ) : Finset I := univ.filter fun x => c x = a

noncomputable def activeOutside (c : I → ℕ) (a : ℕ) : Finset I :=
  univ.filter fun x => c x ≠ a ∧ 2 ≤ (level c (c x)).card

private theorem disjoint_levels (c : I → ℕ) {a b : ℕ} (n : a ≠ b) : Disjoint (level c a) (level c b) :=
  Finset.disjoint_left.mpr fun _ ha hb => n ((mem_filter.mp ha).2.symm.trans (mem_filter.mp hb).2)

private theorem disjoint_bound (A B : Finset I) (h : Disjoint A B) : A.card+B.card ≤ Fintype.card I := by
  classical
  rw [← Finset.card_union_of_disjoint h]
  exact Finset.card_le_univ _

/-- In a set of size at most five, one color class contains all but at
most two elements belonging to nonsingleton color classes. -/
theorem one_level_leaves_two (c : I → ℕ) (small : Fintype.card I ≤ 5) :
    ∃ a : ℕ, (activeOutside c a).card ≤ 2 := by
  classical
  by_cases big : ∃ a, 3 ≤ (level c a).card
  · obtain ⟨a,ha⟩ := big
    have dis : Disjoint (level c a) (activeOutside c a) := Finset.disjoint_left.mpr
      fun x hx ht => (mem_filter.mp ht).2.1 (mem_filter.mp hx).2
    have bound := disjoint_bound _ _ dis
    exact ⟨a,by omega⟩
  by_cases pair : ∃ a, 2 ≤ (level c a).card
  · obtain ⟨a,ha⟩ := pair
    refine ⟨a,?_⟩
    by_cases any : (activeOutside c a).Nonempty
    · obtain ⟨x,hx⟩ := any
      obtain ⟨xa,hx2⟩ := (mem_filter.mp hx).2
      let b := c x
      have sub : activeOutside c a ⊆ level c b := by
        intro y hy
        obtain ⟨ya,hy2⟩ := (mem_filter.mp hy).2
        apply mem_filter.mpr
        refine ⟨mem_univ _,?_⟩
        by_contra yb
        have ab : Disjoint (level c a) (level c b) := disjoint_levels _ xa.symm
        have outside : Disjoint (level c a ∪ level c b) (level c (c y)) :=
          Finset.disjoint_union_left.mpr ⟨disjoint_levels _ ya.symm,disjoint_levels _ (fun h => yb h.symm)⟩
        have bound := disjoint_bound _ _ outside
        rw [Finset.card_union_of_disjoint ab] at bound
        change 2 ≤ (level c b).card at hx2
        omega
      have upper : (level c b).card ≤ 2 := by
        by_contra! h
        exact big ⟨b,h⟩
      exact (card_le_card sub).trans upper
    · rw [Finset.not_nonempty_iff_eq_empty.mp any]
      simp
  · refine ⟨0,?_⟩
    have none : activeOutside c 0 = ∅ := by
      apply Finset.eq_empty_iff_forall_notMem.mpr
      intro x hx
      exact pair ⟨c x,(mem_filter.mp hx).2.2⟩
    simp [none]

/-- Invariant antichain classes may be omitted completely when restricting
automorphisms. Singleton classes outside the omitted class are already fixed. -/
theorem autos_bound_outside (H : I → I → Prop) (free : TwinFree H)
    (c : I → ℕ) (keep : ∀ (e : H ≃r H) i, c (e i) = c i)
    (flat : ∀ x y, c x = c y → ¬ H x y) (a : ℕ) :
    Nat.card (H ≃r H) ≤ (activeOutside c a).card.factorial := by
  classical
  let T := activeOutside c a
  have invariant (g : H ≃r H) (x : I) : x ∈ T ↔ g x ∈ T := by
    simp [T,activeOutside,keep]
  let restrict := fun g : H ≃r H => g.toEquiv.subtypeEquiv (invariant g)
  have faithful : Function.Injective restrict := by
    intro e f eq
    have on (x : I) (hx : x ∈ T) : e x = f x :=
      congrArg Subtype.val (Equiv.congr_fun eq (⟨x,hx⟩ : T))
    have outside (x : I) (hx : c x ≠ a) : e x = f x := by
      by_cases big : 2 ≤ (level c (c x)).card
      · exact on x (mem_filter.mpr ⟨mem_univ _,hx,big⟩)
      · apply Finset.card_le_one.mp (by omega : (level c (c x)).card ≤ 1) (e x) _ (f x) _
        · exact mem_filter.mpr ⟨mem_univ _,keep e x⟩
        · exact mem_filter.mpr ⟨mem_univ _,keep f x⟩
    ext x
    by_cases cx : c x = a
    · apply free
      funext z
      apply Prod.ext
      · apply propext
        change H (e x) z ↔ H (f x) z
        by_cases cz : c z = a
        · exact iff_of_false (flat _ _ ((keep e x).trans (cx.trans cz.symm)))
            (flat _ _ ((keep f x).trans (cx.trans cz.symm)))
        obtain ⟨y,rfl⟩ := e.surjective z
        have cy : c y ≠ a := fun h => cz ((keep e y).trans h)
        calc
          H (e x) (e y) ↔ H x y := e.map_rel_iff
          _ ↔ H (f x) (f y) := f.map_rel_iff.symm
          _ ↔ H (f x) (e y) := by rw [outside _ cy]
      · apply propext
        change H z (e x) ↔ H z (f x)
        by_cases cz : c z = a
        · exact iff_of_false (flat _ _ (cz.trans (cx.symm.trans (keep e x).symm)))
            (flat _ _ (cz.trans (cx.symm.trans (keep f x).symm)))
        obtain ⟨y,rfl⟩ := e.surjective z
        have cy : c y ≠ a := fun h => cz ((keep e y).trans h)
        calc
          H (e y) (e x) ↔ H y x := e.map_rel_iff
          _ ↔ H (f y) (f x) := f.map_rel_iff.symm
          _ ↔ H (e y) (f x) := by rw [outside _ cy]
    · exact outside _ cx
  let : Fintype (H ≃r H) := Fintype.ofInjective restrict faithful
  have bound := Fintype.card_le_of_injective restrict faithful
  simpa only [Nat.card_eq_fintype_card,Fintype.card_perm,Fintype.card_coe] using bound

noncomputable def preds (H : I → I → Prop) (x : I) : Finset I := by
  classical exact univ.filter fun y => H y x

noncomputable def predNumber (H : I → I → Prop) (x : I) := (preds H x).card

theorem pred_invariant (H : I → I → Prop) (g : H ≃r H) (x : I) :
    predNumber H (g x) = predNumber H x := by
  classical
  have mapping : (preds H x).map g.toEmbedding = preds H (g x) := by
    ext y
    constructor
    · intro hy
      obtain ⟨z,hz,rfl⟩ := mem_map.mp hy
      exact mem_filter.mpr ⟨mem_univ _,g.map_rel_iff.mpr (mem_filter.mp hz).2⟩
    · intro hy
      obtain ⟨z,rfl⟩ := g.surjective y
      exact mem_map.mpr ⟨z,mem_filter.mpr ⟨mem_univ _,g.map_rel_iff.mp (mem_filter.mp hy).2⟩,rfl⟩
  unfold predNumber
  rw [← mapping,Finset.card_map]

theorem pred_strict (H : I → I → Prop) (irr : ∀ x, ¬ H x x) (tr : ∀ {x y z}, H x y → H y z → H x z)
    {x y : I} (hxy : H x y) : predNumber H x < predNumber H y := by
  classical
  have old : x ∉ preds H x := fun hx => irr x (mem_filter.mp hx).2
  have inc : insert x (preds H x) ⊆ preds H y := by
    intro z hz
    rcases mem_insert.mp hz with h|h
    · subst z
      exact mem_filter.mpr ⟨mem_univ _,hxy⟩
    · exact mem_filter.mpr ⟨mem_univ _,tr (mem_filter.mp h).2 hxy⟩
  have card := card_le_card inc
  rw [card_insert_of_notMem old] at card
  exact card

theorem poset_autos_bound (H : I → I → Prop) (free : TwinFree H) (irr : ∀ x, ¬ H x x)
    (tr : ∀ {x y z}, H x y → H y z → H x z) (a : ℕ) :
    Nat.card (H ≃r H) ≤ (activeOutside (predNumber H) a).card.factorial :=
  autos_bound_outside H free _ (pred_invariant H) (fun _ _ eq h => (pred_strict H irr tr h).ne eq) a

theorem five_autos (H : I → I → Prop) (free : TwinFree H) (irr : ∀ x, ¬ H x x)
    (tr : ∀ {x y z}, H x y → H y z → H x z) (small : Fintype.card I ≤ 5) :
    Nat.card (H ≃r H) ≤ 2 := by
  obtain ⟨a,ha⟩ := one_level_leaves_two (predNumber H) small
  exact (poset_autos_bound H free irr tr a).trans (Nat.factorial_le ha)

/-- On six vertices a level of size at least three either determines the
action up to two remaining vertices, or the whole set is two levels of three. -/
theorem six_level_options (c : I → ℕ) (small : Fintype.card I ≤ 6) :
    (∀ z : ℕ, Fintype.card {i // c i = z} ≤ 2) ∨
    (∃ a : ℕ, (activeOutside c a).card ≤ 2) ∨
    ∃ a b : ℕ, a < b ∧ Fintype.card {i // c i = a} = 3 ∧
      Fintype.card {i // c i = b} = 3 ∧ ∀ i, c i = a ∨ c i = b := by
  classical
  have counts (z : ℕ) : Fintype.card {i // c i = z} = (level c z).card := Fintype.card_subtype _
  by_cases thin : ∀ z : ℕ, Fintype.card {i // c i = z} ≤ 2
  · exact Or.inl thin
  right
  push Not at thin
  obtain ⟨a,ha⟩ := thin
  rw [counts] at ha
  by_cases few : (activeOutside c a).card ≤ 2
  · exact Or.inl ⟨a,few⟩
  right
  have dis : Disjoint (level c a) (activeOutside c a) := Finset.disjoint_left.mpr
    fun x hx ht => (mem_filter.mp ht).2.1 (mem_filter.mp hx).2
  have both := disjoint_bound _ _ dis
  have ca : (level c a).card = 3 := by omega
  have t : (activeOutside c a).card = 3 := by omega
  obtain ⟨x,hx⟩ := Finset.card_pos.mp (by omega : 0 < (activeOutside c a).card)
  let b := c x
  obtain ⟨xa,nb⟩ := (mem_filter.mp hx).2
  change 2 ≤ (level c b).card at nb
  have neq : a ≠ b := fun e => xa e.symm
  have ab := disjoint_levels c neq
  have cmax := disjoint_bound _ _ ab
  have cb : (level c b).card = 3 := by
    by_contra ne
    have less : (level c b).card < (activeOutside c a).card := by omega
    obtain ⟨y,hy,hb⟩ := Finset.exists_mem_notMem_of_card_lt_card less
    obtain ⟨ya,ny⟩ := (mem_filter.mp hy).2
    have yb : c y ≠ b := fun h => hb (mem_filter.mpr ⟨mem_univ _,h⟩)
    have out : Disjoint (level c a ∪ level c b) (level c (c y)) :=
      Finset.disjoint_union_left.mpr ⟨disjoint_levels _ ya.symm,disjoint_levels _ yb.symm⟩
    have triple := disjoint_bound _ _ out
    rw [Finset.card_union_of_disjoint ab] at triple
    omega
  have all : level c a ∪ level c b = univ := by
    apply Finset.eq_univ_of_card
    rw [Finset.card_union_of_disjoint ab]
    omega
  have cover (i : I) : c i = a ∨ c i = b := by
    have hi : i ∈ level c a ∪ level c b := all ▸ mem_univ i
    simpa only [Finset.mem_union,level,mem_filter,mem_univ,true_and] using hi
  rcases lt_or_gt_of_ne neq with h|h
  · exact ⟨a,b,h,(counts a).trans ca,(counts b).trans cb,cover⟩
  · exact ⟨b,a,h,(counts b).trans cb,(counts a).trans ca,fun i => (cover i).symm⟩

#print axioms six_level_options

#print axioms one_level_leaves_two
#print axioms autos_bound_outside
#print axioms five_autos

end DeckLocal.RigidCore

