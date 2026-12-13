import DeckLocal.RigidCoreCoprimeOrbits

/-! The only seven-point twin-free strict quotients with more than two
automorphisms have two disjoint point orbits of size three. -/

namespace DeckLocal.RigidCore

open Finset

variable {I : Type*} [Fintype I]

private noncomputable def orbitColor (H : I → I → Prop) (i : I) : ℕ := by
  classical exact (Fintype.equivFin (Finset I) (autoOrbit H i)).val

private theorem orbitColor_eq (H : I → I → Prop) (i x : I) :
    orbitColor H i = orbitColor H x ↔ i ∈ autoOrbit H x := by
  classical
  constructor
  · intro h
    have sets : autoOrbit H i = autoOrbit H x := (Fintype.equivFin (Finset I)).injective (Fin.ext h)
    exact sets ▸ self_mem_autoOrbit H i
  · intro h
    exact congrArg (fun S => (Fintype.equivFin (Finset I) S).val) (orbit_same H h)

private theorem color_fiber (H : I → I → Prop) (x : I) :
    (univ.filter fun i => orbitColor H i = orbitColor H x) = autoOrbit H x := by
  ext i
  simp [orbitColor_eq]

private theorem orbit_card_le_autos (H : I → I → Prop) (x : I) : (autoOrbit H x).card ≤ Nat.card (H ≃r H) := by
  classical
  let : Fintype (H ≃r H) := Fintype.ofInjective (fun g : H ≃r H => g.toEquiv) (fun _ _ e => RelIso.ext (Equiv.congr_fun e))
  let f := fun g : H ≃r H => (⟨g x,(mem_autoOrbit H x _).mpr ⟨g,rfl⟩⟩ : autoOrbit H x)
  have onto : Function.Surjective f := by
    rintro ⟨y,hy⟩
    obtain ⟨g,hg⟩ := (mem_autoOrbit H _ _).mp hy
    exact ⟨g,Subtype.ext hg⟩
  simpa only [Fintype.card_coe,Nat.card_eq_fintype_card] using Fintype.card_le_of_surjective f onto

private theorem two_sizes {m n : ℕ} (hm : 4 ≤ m) (hn : 0 < n) (sum : m+n ≤ 7)
    (nc : ¬ m.Coprime n) : m = 4 ∧ n = 2 := by
  have high : m ≤ 6 := by omega
  have upper : n ≤ 3 := by omega
  interval_cases m <;> interval_cases n <;> norm_num at *

theorem seven_orbit_options (H : I → I → Prop) (free : TwinFree H) (irr : ∀ i, ¬ H i i)
    (tr : ∀ {i j z}, H i j → H j z → H i z) (small : Fintype.card I ≤ 7) :
    Nat.card (H ≃r H) ≤ 2 ∨ ∃ x y, Disjoint (autoOrbit H x) (autoOrbit H y) ∧
      (autoOrbit H x).card = 3 ∧ (autoOrbit H y).card = 3 := by
  classical
  let c := orbitColor H
  have keeps (g : H ≃r H) (i : I) : c (g i) = c i := (orbitColor_eq H _ _).mpr ((mem_autoOrbit H _ _).mpr ⟨g,rfl⟩)
  have flat (x y : I) (h : c x = c y) : ¬ H x y := by
    obtain ⟨g,eq⟩ := (mem_autoOrbit H _ _).mp ((orbitColor_eq H _ _).mp h)
    exact fun edge => (pred_strict H irr tr edge).ne (eq ▸ pred_invariant H g y)
  have dis_size (x y : I) (h : y ∉ autoOrbit H x) : (autoOrbit H x).card+(autoOrbit H y).card ≤ Fintype.card I := by
    rw [← card_union_of_disjoint (orbit_disjoint H h)]
    exact card_le_univ _
  have orb3 (x : I) : (autoOrbit H x).card ≤ 3 := by
    by_contra! high
    obtain ⟨y,hxy,nc⟩ := orbit_needs_shared_divisor H free irr tr x (by omega)
    have pos := card_pos.mpr ⟨y,self_mem_autoOrbit H y⟩
    obtain ⟨sx,sy⟩ := two_sizes high pos ((dis_size x y hxy).trans small) nc
    have sub : activeOutside c (c x) ⊆ autoOrbit H y := by
      intro z hz
      have non : c z ≠ c x := (mem_filter.mp hz).2.1
      have double : 2 ≤ (univ.filter fun i => c i = c z).card := (mem_filter.mp hz).2.2
      rw [color_fiber H z] at double
      by_contra outside
      have xz := orbit_disjoint H (fun h => non ((orbitColor_eq H z x).mpr h))
      have yz := orbit_disjoint H outside
      have d : Disjoint (autoOrbit H x ∪ autoOrbit H y) (autoOrbit H z) := Finset.disjoint_union_left.mpr ⟨xz,yz⟩
      have bound := Finset.card_le_univ ((autoOrbit H x ∪ autoOrbit H y) ∪ autoOrbit H z)
      rw [card_union_of_disjoint d,card_union_of_disjoint (orbit_disjoint H hxy)] at bound
      omega
    have limit : (activeOutside c (c x)).card ≤ 2 := (card_le_card sub).trans sy.le
    have bound := autos_bound_outside H free c keeps flat (c x)
    have smallG : Nat.card (H ≃r H) ≤ 2 := bound.trans (Nat.factorial_le limit)
    have orbit := orbit_card_le_autos H x
    omega
  by_cases thin : ∀ x, (autoOrbit H x).card ≤ 2
  · left
    apply binary_seven_autos H free c _ keeps flat small
    intro a
    rw [Fintype.card_subtype]
    by_cases attained : ∃ x, c x = a
    · obtain ⟨x,rfl⟩ := attained
      rw [color_fiber H x]
      exact thin x
    · have empty : (univ.filter fun i => c i = a) = ∅ := Finset.eq_empty_iff_forall_notMem.mpr
        fun z hz => attained ⟨z,(mem_filter.mp hz).2⟩
      simp [empty]
  · push Not at thin
    obtain ⟨x,big⟩ := thin
    obtain ⟨y,hxy,nc⟩ := orbit_needs_shared_divisor H free irr tr x (by omega)
    have three : (autoOrbit H x).card = 3 := by have h := orb3 x; omega
    rw [three] at nc
    have hy : (autoOrbit H y).card = 3 := by
      have pos := card_pos.mpr ⟨y,self_mem_autoOrbit H y⟩
      have up := orb3 y
      generalize h : (autoOrbit H y).card = p at *
      interval_cases p <;> norm_num at *
    exact Or.inr ⟨x,y,orbit_disjoint H hxy,three,hy⟩

#print axioms seven_orbit_options

end DeckLocal.RigidCore

