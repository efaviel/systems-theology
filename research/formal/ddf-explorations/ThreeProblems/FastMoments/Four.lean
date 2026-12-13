import FastMoments.Edges

namespace FastMoments.Four

open Finset

abbrev V := Fin 4
abbrev Matrix4 := V → V → ℕ

def key : V → V → Fin 7 := ![![0,1,2,3], ![1,0,4,5], ![2,4,0,6], ![3,5,6,0]]
def spoke : Fin 3 → Fin 7 := ![3,5,6]
def opposite : Fin 3 → Fin 7 := ![4,2,1]
def values (u : Edges) : Fin 7 → ℕ := ![0,u.ab,u.ac,u.ad,u.bc,u.bd,u.cd]
def matrix (u : Edges) (i j : V) : ℕ := values u (key i j)
def pack (f : Matrix4) (g : Equiv.Perm V) : Edges :=
  ⟨f (g 0) (g 1), f (g 0) (g 2), f (g 0) (g 3),
    f (g 1) (g 2), f (g 1) (g 3), f (g 2) (g 3)⟩

theorem matrix_pack (f : Matrix4) (symm : ∀ x y, f x y = f y x) (zero : ∀ x, f x x = 0)
    (g : Equiv.Perm V) (x y : V) : matrix (pack f g) x y = f (g x) (g y) := by
  fin_cases x <;> fin_cases y <;> simp [matrix, pack, values, key, zero, symm] <;> apply symm

private theorem spoke_value (u : Edges) (i : Fin 3) : values u (spoke i) = u.spokes i := by
  fin_cases i <;> rfl

private theorem opposite_value (u : Edges) (i : Fin 3) : values u (opposite i) = u.opposite i := by
  fin_cases i <;> rfl

private def lift3 (p : Equiv.Perm (Fin 3)) : Equiv.Perm V :=
  (finSumFinEquiv (m := 3) (n := 1)).symm.trans
    ((Equiv.sumCongr p (Equiv.refl (Fin 1))).trans finSumFinEquiv)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem lift3_keys :
    ∀ p : Equiv.Perm (Fin 3), lift3 p 3 = 3 ∧ ∀ x y : V,
      (key x y = 0 ∧ key (lift3 p x) (lift3 p y) = 0) ∨
      (∃ i : Fin 3, key x y = spoke i ∧ key (lift3 p x) (lift3 p y) = spoke (p i)) ∨
      (∃ i : Fin 3, key x y = opposite i ∧ key (lift3 p x) (lift3 p y) = opposite (p i)) := by decide +kernel

private theorem fix_three (u v : Edges) (p : Equiv.Perm (Fin 3))
    (sp : ∀ i, u.spokes i = v.spokes (p i)) (op : ∀ i, u.opposite i = v.opposite (p i))
    (x y : V) : matrix u x y = matrix v (lift3 p x) (lift3 p y) := by
  rcases (lift3_keys p).2 x y with ha | ⟨i,l,r⟩ | ⟨i,l,r⟩
  · simp only [matrix, ha.1, ha.2]; rfl
  · simpa only [matrix, l, r, spoke_value] using sp i
  · simpa only [matrix, l, r, opposite_value] using op i

private theorem swap_first (u : Edges) (x y : V) :
    matrix u.swapFirst x y = matrix u (Equiv.swap 0 1 x) (Equiv.swap 0 1 y) := by
  fin_cases x <;> fin_cases y <;> rfl

def PurePair {A : Type} (c : V → A) (g : Equiv.Perm V) : Prop :=
  c (g 0) = c (g 1) ∧ c (g 0) ≠ c (g 2) ∧ c (g 0) ≠ c (g 3)

def Triple {A : Type} (c : V → A) (g : Equiv.Perm V) : Prop :=
  c (g 0) = c (g 1) ∧ c (g 1) = c (g 2)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 3000000 in
private theorem finite_patterns :
    ∀ c : V → V, Function.Injective c ∨ ∃ g : Equiv.Perm V,
      (c (g 0) = c (g 1) ∧ c (g 0) ≠ c (g 2) ∧ c (g 0) ≠ c (g 3)) ∨
      (c (g 0) = c (g 1) ∧ c (g 1) = c (g 2)) := by decide +kernel

theorem color_patterns {A : Type} (c : V → A) :
    Function.Injective c ∨ ∃ g : Equiv.Perm V, PurePair c g ∨ Triple c g := by
  classical
  let rep (a : A) := if h : ∃ i, c i = a then Classical.choose h else (0 : V)
  have right (i : V) : c (rep (c i)) = c i := by
    dsimp [rep]
    have existsI : ∃ j, c j = c i := ⟨i,rfl⟩
    rw [dite_eq_left existsI]
    exact Classical.choose_spec existsI
  have same (i j : V) : rep (c i) = rep (c j) ↔ c i = c j :=
    ⟨fun e => (right i).symm.trans ((congrArg c e).trans (right j)), congrArg rep⟩
  rcases finite_patterns (fun i => rep (c i)) with injective | ⟨g,pair|triple⟩
  · exact .inl (fun _ _ h => injective ((same _ _).mpr h))
  · exact .inr ⟨g,.inl ⟨(same _ _).mp pair.1, (same _ _).not.mp pair.2.1, (same _ _).not.mp pair.2.2⟩⟩
  · exact .inr ⟨g,.inr ⟨(same _ _).mp triple.1, (same _ _).mp triple.2⟩⟩

set_option maxHeartbeats 700000 in
/-- The listed numerical data determine the edge masses with preservation
of every aligned vertex color. -/
theorem rigidity {A : Type} (c : V → A) (f h : Matrix4)
    (sf : ∀ x y, f x y = f y x) (sh : ∀ x y, h x y = h y x)
    (zf : ∀ x, f x x = 0) (zh : ∀ x, h x x = 0)
    (rows : ∀ g, (pack f g).row = (pack h g).row)
    (ties : ∀ (g : Equiv.Perm V) i j, c (g i) = c (g j) → (pack f g).row i = (pack f g).row j)
    (mom : ∀ g, ∀ j ≤ 3, (pack f g).moment j = (pack h g).moment j)
    (named : ∀ x y, x ≠ y →
      (∀ z, z ≠ x → z ≠ y → c z ≠ c x ∧ c z ≠ c y) → f x y = h x y) :
    ∃ g : Equiv.Perm V, (∀ i, c i = c (g i)) ∧ ∀ i j, f i j = h (g i) (g j) := by
  classical
  rcases color_patterns c with inj | ⟨g, shape⟩
  · refine ⟨Equiv.refl _, fun _ => rfl, fun x y => ?_⟩
    by_cases eq : x = y
    · subst y; simp [zf,zh]
    · exact named x y eq fun _ dx dy => ⟨fun z => dx (inj z), fun z => dy (inj z)⟩
  have restore (p : Equiv.Perm V) (colors : ∀ x, c (g x) = c (g (p x)))
      (edges : ∀ x y, matrix (pack f g) x y = matrix (pack h g) (p x) (p y)) :
      ∃ e : Equiv.Perm V, (∀ i, c i = c (e i)) ∧ ∀ i j, f i j = h (e i) (e j) := by
    refine ⟨g.symm.trans (p.trans g), ?_, ?_⟩
    · intro i; simpa using colors (g.symm i)
    · intro i j
      simpa only [matrix_pack f sf zf, matrix_pack h sh zh, Equiv.apply_symm_apply,
        Equiv.trans_apply] using edges (g.symm i) (g.symm j)
  rcases shape with ⟨eq01, ne02, ne03⟩ | ⟨eq01, eq12⟩
  · have apart (x : V) (z : V) (dx : z ≠ g 0) (dy : z ≠ g 1) (inside : x = 0 ∨ x = 1) :
        c z ≠ c (g x) := by
      obtain ⟨v,rfl⟩ := g.surjective z
      rcases inside with rfl | rfl <;> fin_cases v <;> simp_all <;> exact Ne.symm (by assumption)
    have ab := named (g 0) (g 1) (g.injective.ne (by decide)) (fun z dz0 dz1 =>
      ⟨apart 0 z dz0 dz1 (.inl rfl), apart 1 z dz0 dz1 (.inr rfl)⟩)
    have cd := named (g 2) (g 3) (g.injective.ne (by decide)) (fun z dz2 dz3 => by
      obtain ⟨v,rfl⟩ := g.surjective z
      fin_cases v <;> simp_all)
    rcases Edges.pair_block _ _ (rows g) (ties g 0 1 eq01) ab cd (mom g 2 (by decide)) with e | e
    · exact restore (Equiv.refl _) (fun _ => rfl) (fun _ _ => by rw [e]; rfl)
    · apply restore (Equiv.swap 0 1)
      · intro i; fin_cases i <;> simp_all [Equiv.swap_apply_def]
      · intro x y; rw [e]; exact swap_first _ x y
  · obtain ⟨p, sp, op⟩ := Edges.triple_block _ _ (rows g) (ties g 0 1 eq01) (ties g 1 2 eq12) (mom g)
    apply restore (lift3 p)
    · intro i
      by_cases hi : i = 3
      · simp [hi,(lift3_keys p).1]
      · have not3 : lift3 p i ≠ 3 := fun h => hi ((lift3 p).injective (h.trans (lift3_keys p).1.symm))
        have same (j : V) (hj : j ≠ 3) : c (g j) = c (g 0) := by
          fin_cases j
          · rfl
          · exact eq01.symm
          · exact (eq01.trans eq12).symm
          · exact (hj rfl).elim
        exact (same i hi).trans (same _ not3).symm
    · exact fix_three _ _ p sp op

#print axioms rigidity

end FastMoments.Four
