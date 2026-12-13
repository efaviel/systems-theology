import DeckLocal.RigidCorePairedSymmetry

/-! Incidence between automorphism orbits is biregular. In a twin-free
strict poset every nonsingleton orbit must see another orbit whose
cardinality shares a nontrivial divisor with its own. -/

namespace DeckLocal.RigidCore

open Finset

variable {I : Type*} [Fintype I]

noncomputable def autoOrbit (H : I → I → Prop) (x : I) : Finset I := by
  classical exact univ.filter fun y => ∃ g : H ≃r H, g x = y

theorem mem_autoOrbit (H : I → I → Prop) (x y : I) :
    y ∈ autoOrbit H x ↔ ∃ g : H ≃r H, g x = y := by classical simp [autoOrbit]

theorem self_mem_autoOrbit (H : I → I → Prop) (x : I) : x ∈ autoOrbit H x :=
  (mem_autoOrbit H x x).mpr ⟨RelIso.refl H,rfl⟩

theorem move_mem (H : I → I → Prop) (g : H ≃r H) (x z : I) :
    g z ∈ autoOrbit H x ↔ z ∈ autoOrbit H x := by
  rw [mem_autoOrbit,mem_autoOrbit]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨f.trans g.symm,by change g.symm (f x) = z; rw [h,g.symm_apply_apply]⟩
  · rintro ⟨f,h⟩
    exact ⟨f.trans g,congrArg g h⟩

theorem orbit_same (H : I → I → Prop) {x y : I} (h : y ∈ autoOrbit H x) : autoOrbit H y = autoOrbit H x := by
  obtain ⟨g,rfl⟩ := (mem_autoOrbit H _ _).mp h
  ext z
  rw [mem_autoOrbit,mem_autoOrbit]
  constructor
  · rintro ⟨f,h⟩
    exact ⟨g.trans f,h⟩
  · rintro ⟨f,h⟩
    exact ⟨g.symm.trans f,by change f (g.symm (g x)) = z; rw [g.symm_apply_apply,h]⟩

theorem orbit_disjoint (H : I → I → Prop) {x y : I} (h : y ∉ autoOrbit H x) :
    Disjoint (autoOrbit H x) (autoOrbit H y) := by
  apply Finset.disjoint_left.mpr
  intro z hx hy
  have eq := (orbit_same H hy).symm.trans (orbit_same H hx)
  exact h (eq ▸ self_mem_autoOrbit H y)

private theorem orbit_row_card (H R : I → I → Prop) (inv : ∀ (g : H ≃r H) i j, R (g i) (g j) ↔ R i j)
    (x y a : I) (ha : a ∈ autoOrbit H x) [DecidableRel R] :
    ((autoOrbit H y).filter (R a)).card = ((autoOrbit H y).filter (R x)).card := by
  classical
  obtain ⟨g,rfl⟩ := (mem_autoOrbit H _ _).mp ha
  symm
  apply card_bij (fun z _ => g z)
  · intro z hz
    exact mem_filter.mpr ⟨(move_mem H g y z).mpr (mem_filter.mp hz).1,(inv g x z).mpr (mem_filter.mp hz).2⟩
  · exact fun _ _ _ _ e => g.injective e
  · intro z hz
    obtain ⟨w,rfl⟩ := g.surjective z
    exact ⟨w,mem_filter.mpr ⟨(move_mem H g y w).mp (mem_filter.mp hz).1,(inv g x w).mp (mem_filter.mp hz).2⟩,rfl⟩

/-- Every two rows agree on a coprime-sized orbit. This applies to any
binary incidence preserved by all automorphisms of H. -/
theorem coprime_orbit_rows (H R : I → I → Prop) (inv : ∀ (g : H ≃r H) i j, R (g i) (g j) ↔ R i j)
    (x y : I) (cop : (autoOrbit H x).card.Coprime (autoOrbit H y).card)
    (u : I) (hu : u ∈ autoOrbit H x) : R u y ↔ R x y := by
  classical
  let A := autoOrbit H x
  let B := autoOrbit H y
  let row := (B.filter (R x)).card
  let col := (A.filter fun z => R z y).card
  have rows (i : I) (hi : i ∈ A) : (∑ j ∈ B, if R i j then 1 else 0) = row := by
    simpa only [Finset.sum_boole,Nat.cast_id] using orbit_row_card H R inv x y i hi
  have cols (j : I) (hj : j ∈ B) : (∑ i ∈ A, if R i j then 1 else 0) = col := by
    simpa only [Finset.sum_boole,Nat.cast_id] using orbit_row_card H (fun i j => R j i) (fun g i j => inv g j i) y x j hj
  have total : A.card * row = B.card * col := by
    calc
      _ = ∑ i ∈ A, ∑ j ∈ B, if R i j then 1 else 0 := by
        rw [Finset.sum_congr rfl rows]
        simp
      _ = ∑ j ∈ B, ∑ i ∈ A, if R i j then 1 else 0 := Finset.sum_comm
      _ = _ := by rw [Finset.sum_congr rfl cols]; simp
  have divides : B.card ∣ row := cop.symm.dvd_of_dvd_mul_left ⟨col,total⟩
  let table := fun i : I => B.filter (R i)
  have constant (i : I) (hi : i ∈ A) : (table i).card = row := orbit_row_card H R inv _ _ _ hi
  have all_or_none : row = 0 ∨ row = B.card := by
    by_cases z : row = 0
    · exact Or.inl z
    · exact Or.inr (Nat.le_antisymm (card_le_card (filter_subset _ _)) (Nat.le_of_dvd (Nat.pos_of_ne_zero z) divides))
  have same : table u = table x := by
    rcases all_or_none with z|f
    · have a : table u = ∅ := Finset.card_eq_zero.mp ((constant _ hu).trans z)
      have b : table x = ∅ := Finset.card_eq_zero.mp z
      rw [a,b]
    · have full (i : I) (hi : i ∈ A) : table i = B := Finset.eq_of_subset_of_card_le (filter_subset ..)
        ((constant i hi).trans f).ge
      rw [full _ hu,full _ (self_mem_autoOrbit H x)]
  have mem (i : I) : y ∈ table i ↔ R i y := by simp [table,B,self_mem_autoOrbit]
  exact (mem u).symm.trans ((by rw [same] : y ∈ table u ↔ y ∈ table x).trans (mem x))

theorem orbit_needs_shared_divisor (H : I → I → Prop) (free : TwinFree H) (irr : ∀ i, ¬ H i i)
    (tr : ∀ {i j z}, H i j → H j z → H i z) (x : I) (large : 2 ≤ (autoOrbit H x).card) :
    ∃ y, y ∉ autoOrbit H x ∧ ¬ (autoOrbit H x).card.Coprime (autoOrbit H y).card := by
  classical
  by_contra! all
  have another : ∃ u ∈ autoOrbit H x, u ≠ x := by
    by_contra! no
    have s : autoOrbit H x ⊆ {x} := fun z hz => mem_singleton.mpr (no z hz)
    have tiny := card_le_card s
    simp only [card_singleton] at tiny
    omega
  obtain ⟨u,hu,neq⟩ := another
  obtain ⟨g,hg⟩ := (mem_autoOrbit H x u).mp hu
  have pu : predNumber H u = predNumber H x := hg ▸ pred_invariant H g x
  apply neq
  apply free
  funext y
  by_cases inside : y ∈ autoOrbit H x
  · obtain ⟨h,rfl⟩ := (mem_autoOrbit H _ _).mp inside
    have ph := pred_invariant H h x
    have flat (a b : I) (eq : predNumber H a = predNumber H b) := fun e => (pred_strict H irr tr e).ne eq
    exact Prod.ext (propext (iff_of_false (flat u (h x) (pu.trans ph.symm)) (flat x (h x) ph.symm)))
      (propext (iff_of_false (flat (h x) u (ph.trans pu.symm)) (flat (h x) x ph)))
  · apply Prod.ext
    · exact propext (coprime_orbit_rows H H (fun e _ _ => e.map_rel_iff) x y (all y inside) u hu)
    · exact propext (coprime_orbit_rows H (fun i j => H j i) (fun e _ _ => e.map_rel_iff) x y (all y inside) u hu)

#print axioms coprime_orbit_rows
#print axioms orbit_needs_shared_divisor

end DeckLocal.RigidCore

