import DeckLocal.RigidCoreLevels

/-! On binary invariant antichains, every genuinely moving pair needs a
second pair with the same swap behavior. With fewer than eight vertices
all moving pairs therefore have the same behavior. -/

namespace DeckLocal.RigidCore

open Finset

variable {I : Type*} [Fintype I]

private def synced (H : I → I → Prop) (x y : I) : Prop := ∀ g : H ≃r H, g x = x ↔ g y = y

private noncomputable def syncClass (H : I → I → Prop) (x : I) : Finset I := by
  classical exact univ.filter (synced H x)

private theorem binary_contains (c : I → ℕ) (binary : ∀ a, Fintype.card {i // c i = a} ≤ 2)
    {x y z : I} (xy : x ≠ y) (cy : c y = c x) (cz : c z = c x) : z = x ∨ z = y := by
  classical
  by_contra! ne
  let S : Finset I := {x,y,z}
  have card : S.card = 3 := by simp [S,xy,ne.1.symm,ne.2.symm]
  have sub : S ⊆ univ.filter (fun i => c i = c x) := by
    intro t ht
    simp only [S,mem_insert,mem_singleton] at ht
    rcases ht with h|h|h <;> subst t <;> simp [cy,cz]
  have bound := Finset.card_le_card sub
  have lim := binary (c x)
  rw [Fintype.card_subtype] at lim
  omega

private theorem pair_effect {H : I → I → Prop} (c : I → ℕ)
    (binary : ∀ a, Fintype.card {i // c i = a} ≤ 2) (keep : ∀ (g : H ≃r H) i, c (g i) = c i)
    {x y : I} (xy : x ≠ y) (cy : c y = c x) (g : H ≃r H) :
    (g x = x ∧ g y = y) ∨ (g x = y ∧ g y = x) := by
  have first := binary_contains c binary xy cy (keep g x)
  have second := binary_contains c binary xy cy ((keep g y).trans cy)
  have ne := g.injective.ne xy
  rcases first with h|h <;> rcases second with d|d <;> simp_all

private theorem pair_sync {H : I → I → Prop} (c : I → ℕ)
    (binary : ∀ a, Fintype.card {i // c i = a} ≤ 2) (keep : ∀ (g : H ≃r H) i, c (g i) = c i)
    {x y : I} (xy : x ≠ y) (cy : c y = c x) : synced H x y := by
  intro g
  rcases pair_effect c binary keep xy cy g with h|h
  · simp [h.1,h.2]
  · simp [h.1,h.2,xy,xy.symm]

private theorem four_share_swap (H : I → I → Prop) (free : TwinFree H) (c : I → ℕ)
    (binary : ∀ a, Fintype.card {i // c i = a} ≤ 2) (keep : ∀ (g : H ≃r H) i, c (g i) = c i)
    (flat : ∀ x y, c x = c y → ¬ H x y) (x : I) (g : H ≃r H) (moved : g x ≠ x) :
    4 ≤ (syncClass H x).card := by
  classical
  have separate : ∃ y, profile H x y ≠ profile H (g x) y := by
    by_contra! eq
    exact moved (free (funext eq)).symm
  obtain ⟨y,probe⟩ := separate
  have distinctColors : c x ≠ c y := by
    intro eq
    have eq' := (keep g x).trans eq
    apply probe
    simp [profile,flat x y eq,flat y x eq.symm,flat (g x) y eq',flat y (g x) eq'.symm]
  have implication (h : H ≃r H) (hy : h y = y) : h x = x := by
    rcases pair_effect c binary keep moved.symm (keep g x) h with fixed|swapped
    · exact fixed.1
    · exfalso
      have same := profile_of_copy h (fun _ _ => h.map_rel_iff) x y
      rw [swapped.1,hy] at same
      exact probe same.symm
  have ym : g y ≠ y := fun h => moved (implication g h)
  have xy : synced H x y := by
    intro h
    refine ⟨fun hx => ?_,implication h⟩
    by_contra hy
    have fx := pair_effect c binary keep moved.symm (keep g x) h
    have fy := pair_effect c binary keep ym.symm (keep g y) h
    have gx : h (g x) = g x := (fx.resolve_right (fun d => moved (d.1.symm.trans hx))).2
    have gy : h (g y) = y := (fy.resolve_left (fun d => hy d.1)).2
    have contradiction := implication (g.trans h) gy
    change h (g x) = x at contradiction
    exact moved (gx.symm.trans contradiction)
  have xx := pair_sync c binary keep moved.symm (keep g x)
  have yy := pair_sync c binary keep ym.symm (keep g y)
  have xy' : synced H x (g y) := fun e => (xy e).trans (yy e)
  have d1 : x ≠ y := fun h => distinctColors (congrArg c h)
  have d2 : x ≠ g y := fun h => distinctColors ((congrArg c h).trans (keep g y))
  have d3 : g x ≠ y := fun h => distinctColors ((keep g x).symm.trans (congrArg c h))
  have d4 : g x ≠ g y := g.injective.ne d1
  let S : Finset I := {x,g x,y,g y}
  have card : S.card = 4 := by simp [S,moved.symm,d1,d2,d3,d4,ym.symm]
  have sub : S ⊆ syncClass H x := by
    intro u hu
    apply mem_filter.mpr
    refine ⟨mem_univ _,?_⟩
    simp only [S,mem_insert,mem_singleton] at hu
    rcases hu with h|h|h|h
    · subst u
      exact fun _ => Iff.rfl
    · exact h ▸ xx
    · exact h ▸ xy
    · exact h ▸ xy'
  exact card ▸ Finset.card_le_card sub

/-- For a twin-free binary relation on at most seven vertices an invariant
partition into antichains of size at most two leaves at most two
automorphisms, irrespective of the number of colors. -/
theorem binary_seven_autos (H : I → I → Prop) (free : TwinFree H) (c : I → ℕ)
    (binary : ∀ a, Fintype.card {i // c i = a} ≤ 2) (keep : ∀ (g : H ≃r H) i, c (g i) = c i)
    (flat : ∀ x y, c x = c y → ¬ H x y) (small : Fintype.card I ≤ 7) : Nat.card (H ≃r H) ≤ 2 := by
  classical
  by_cases active : ∃ (x : I) (g : H ≃r H), g x ≠ x
  · obtain ⟨x,g,hx⟩ := active
    have syncedAll (y : I) (f : H ≃r H) (hy : f y ≠ y) : synced H x y := by
      by_contra no
      have dis : Disjoint (syncClass H x) (syncClass H y) := Finset.disjoint_left.mpr fun z l r =>
        no (fun e => ((mem_filter.mp l).2 e).trans ((mem_filter.mp r).2 e).symm)
      have bound : (syncClass H x).card + (syncClass H y).card ≤ Fintype.card I := by
        rw [← card_union_of_disjoint dis]
        exact card_le_univ _
      have first := four_share_swap H free c binary keep flat x g hx
      have second := four_share_swap H free c binary keep flat y f hy
      omega
    let act := fun h : H ≃r H => (⟨h x,keep h x⟩ : {i // c i = c x})
    have faithful : Function.Injective act := by
      intro e f eq
      have ex : e x = f x := congrArg Subtype.val eq
      let q := e.trans f.symm
      have fixed : q x = x := by change f.symm (e x) = x; rw [ex,f.symm_apply_apply]
      ext y
      by_contra ne
      have bad : q y ≠ y := by
        intro h
        apply ne
        change f.symm (e y) = y at h
        exact (f.toEquiv.symm_apply_eq).mp h
      exact bad ((syncedAll y q bad q).mp fixed)
    let : Fintype (H ≃r H) := Fintype.ofInjective act faithful
    rw [Nat.card_eq_fintype_card]
    exact (Fintype.card_le_of_injective act faithful).trans (binary (c x))
  · push Not at active
    let : Subsingleton (H ≃r H) := ⟨fun e f => RelIso.ext fun x => (active x e).trans (active x f).symm⟩
    let : Fintype (H ≃r H) := Fintype.ofInjective (fun _ : H ≃r H => ()) (fun _ _ _ => Subsingleton.elim _ _)
    have one : Nat.card (H ≃r H) ≤ 1 := by rw [Nat.card_eq_fintype_card]; exact Fintype.card_le_one_iff_subsingleton.mpr inferInstance
    omega

#print axioms four_share_swap
#print axioms binary_seven_autos

end DeckLocal.RigidCore

