import FastQuotient.Bipartite

/-! No bipartite one-point extension of an odd isolate-free quotient has
all its twin-free deletions isomorphic to that quotient. -/

namespace FastQuotient
open Finset DeckLocal.RigidCore
open scoped Classical
noncomputable section

variable {X Y A : Type} [Fintype X] [Fintype Y] [Fintype A]

def UniformCards {U : Type} (K : U → U → Prop) (H : A → A → Prop) (k : ℕ) : Prop :=
  ∀ (I : Type) [Fintype I] (T : I → I → Prop), Fintype.card I = k →
    TwinFree T → (T ↪r K) → Nonempty (T ≃r H)

private theorem unused_row (b : X → Y → Bool) (cf : ColFree b) [Nonempty Y]
    (many : Fintype.card Y ≤ Fintype.card X) : ∃ i, RowGood b i := by
  classical
  let t := fun y x => b x y
  have sep : Separates t univ univ := fun _ _ _ _ h => cf (funext fun x => h x (mem_univ _))
  obtain ⟨D,_,small,dist⟩ := few_coordinates t univ univ sep
  have positive := Fintype.card_pos (α := Y)
  have less : D.card < (univ : Finset X).card := by simp only [card_univ] at small ⊢; omega
  obtain ⟨i,_,outside⟩ := exists_mem_notMem_of_card_lt_card less
  exact ⟨i,fun j l h => dist j (mem_univ _) l (mem_univ _)
    (fun z hz => h z (fun eq => outside (eq ▸ hz)))⟩

private theorem spare_col (b : X → Y → Bool) (rf : Function.Injective b) (used : rowsUsed b)
    (z : Y) (many : Fintype.card X+1 < Fintype.card Y) :
    ∃ j, j ≠ z ∧ ColGood b j ∧ rowsUsed (dropC b j) := by
  classical
  let t : Option X → Y → Bool := fun o c => o.elim false (fun x => b x c)
  have inj : Function.Injective t := by
    intro u v eq
    cases u with
    | none =>
      cases v with
      | none => rfl
      | some v => obtain ⟨c,hc⟩ := used v; exact False.elim (by simpa [t,hc] using congrFun eq c)
    | some u =>
      cases v with
      | none => obtain ⟨c,hc⟩ := used u; exact False.elim (by simpa [t,hc] using congrFun eq c)
      | some v => exact congrArg some (rf eq)
  have sep : Separates t univ univ := fun _ _ _ _ h => inj (funext fun c => h c (mem_univ _))
  obtain ⟨D,_,small,dist⟩ := few_coordinates t univ univ sep
  have less : (insert z D).card < (univ : Finset Y).card := by
    have ins := card_insert_le z D
    simp only [card_univ,Fintype.card_option] at small ⊢
    omega
  obtain ⟨j,_,outside⟩ := exists_mem_notMem_of_card_lt_card less
  have off (c : Y) (hc : c ∈ D) : c ≠ j := fun eq => outside (eq ▸ mem_insert_of_mem hc)
  have test (a c : Option X) (eq : ∀ y, y ≠ j → t a y = t c y) : a = c :=
    dist a (mem_univ _) c (mem_univ _) (fun v hv => eq v (off v hv))
  refine ⟨j,fun eq => outside (eq ▸ mem_insert_self ..),fun i h eq => Option.some.inj (test (some i) (some h) eq),?_⟩
  intro i
  by_contra bad
  have none : some i = none := test (some i) none (by
    intro y hy
    change b i y = false
    cases e : b i y
    · rfl
    · exact False.elim (bad ⟨⟨y,hy⟩,e⟩))
  cases none

/-- The only data needed of the prescribed card are its number of sources,
number of directed edges, and absence of isolated vertices. -/
theorem no_uniform_odd [Nonempty X] [Nonempty Y] {k : ℕ} (odd : Odd k)
    (b : X → Y → Bool) (rf : Function.Injective b) (cf : ColFree b) (rows : rowsUsed b)
    (size : Fintype.card X + Fintype.card Y = k+1) (H : A → A → Prop) (live : NoIsolate H)
    (law : UniformCards (bip b) H k) : False := by
  classical
  have left (i : X) (good : RowGood b i) : Nonempty (bip (dropR b i) ≃r H) := by
    apply law _ _ _ (free_dropR b rf rows good) (embedBip b (Function.Embedding.subtype _) (.refl _))
    have eq := one_less i
    rw [Fintype.card_sum]
    omega
  have right (j : Y) (free : TwinFree (bip (dropC b j))) : Nonempty (bip (dropC b j) ≃r H) := by
    apply law _ _ _ free (embedBip b (.refl _) (Function.Embedding.subtype _))
    have eq := one_less j
    rw [Fintype.card_sum]
    omega
  by_cases cols : colsUsed b
  · rcases deletion_alternatives b rf cf with ⟨⟨i,gi⟩,⟨j,gj⟩⟩|⟨i,h,gi,gh,lt⟩|⟨j,l,gj,gl,lt⟩
    · obtain ⟨e⟩ := left i gi
      obtain ⟨f⟩ := right j (free_dropC b cf cols gj)
      have eq := (lower_iso e).trans (lower_iso f).symm
      rw [lower_bip (dropR b i) (fun u => rows u.val),
        lower_bip (dropC b j) (used_of_noIsolate (noIsolate_of_iso f live)).1] at eq
      have one := one_less i
      omega
    · obtain ⟨e⟩ := left i gi
      obtain ⟨f⟩ := left h gh
      have eq := (edges_iso e).trans (edges_iso f).symm
      have c := edges_dropR b i
      have d := edges_dropR b h
      omega
    · obtain ⟨e⟩ := right j (free_dropC b cf cols gj)
      obtain ⟨f⟩ := right l (free_dropC b cf cols gl)
      have eq := (edges_iso e).trans (edges_iso f).symm
      have c := edges_dropC b j
      have d := edges_dropC b l
      omega
  · unfold colsUsed at cols
    push Not at cols
    obtain ⟨z,zero⟩ := cols
    by_cases le : Fintype.card Y ≤ Fintype.card X
    · obtain ⟨i,gi⟩ := unused_row b cf le
      obtain ⟨e⟩ := left i gi
      obtain ⟨u,hu⟩ := (used_of_noIsolate (noIsolate_of_iso e live)).2 z
      exact zero u.val hu
    · have gap : Fintype.card X+1 < Fintype.card Y := by obtain ⟨m,hm⟩ := odd; omega
      obtain ⟨j,jz,gj,used⟩ := spare_col b rf rows z gap
      have free : TwinFree (bip (dropC b j)) := free_bip _
        (fun i h eq => gj i h (fun y hy => congrFun eq ⟨y,hy⟩))
        (fun a c eq => Subtype.ext (cf eq)) (Or.inl used)
      obtain ⟨e⟩ := right j free
      obtain ⟨x,hx⟩ := (used_of_noIsolate (noIsolate_of_iso e live)).2 ⟨z,jz.symm⟩
      exact zero x hx

#print axioms no_uniform_odd

end
end FastQuotient

