import DeckFork.Middle

/-! Finite matching of two vertex attributes when all ambiguity is in one fiber. -/

namespace DeckFork

section Matching
variable {α β ι κ : Type*} [Fintype α] [Fintype β] [DecidableEq α] [DecidableEq β]
variable [DecidableEq ι] [DecidableEq κ]

omit [DecidableEq α] [DecidableEq β] in
private theorem fiber_card_congr (e : α ≃ β) (p : α → Prop) (q : β → Prop)
    [DecidablePred p] [DecidablePred q] (h : ∀ x, q (e x) ↔ p x) :
    (Finset.univ.filter p).card = (Finset.univ.filter q).card := by
  rw [← Finset.card_map (f := e.toEmbedding)]
  congr 1
  ext y
  obtain ⟨x,rfl⟩ := e.surjective y
  constructor
  · intro mem
    obtain ⟨z,hz,hz'⟩ := Finset.mem_map.mp mem
    have ez : z = x := e.injective hz'
    subst z
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ _,(h x).2 (Finset.mem_filter.mp hz).2⟩
  · intro mem
    exact Finset.mem_map.mpr ⟨x,Finset.mem_filter.mpr
      ⟨Finset.mem_univ _,(h x).1 (Finset.mem_filter.mp mem).2⟩,rfl⟩

omit [Fintype β] [DecidableEq ι] in
private theorem swap_preserves (q : β → ι) (y z : β) (eq : q y = q z) (v : β) :
    q (Equiv.swap y z v) = q v := by
  by_cases hy : v = y
  · subst v
    simpa using eq.symm
  by_cases hz : v = z
  · subst v
    simpa using eq
  rw [Equiv.swap_apply_of_ne_of_ne hy hz]

omit [Fintype α] [DecidableEq α] [Fintype β] [DecidableEq ι] in
/-- Two named vertices can be fixed while retaining a given fiberwise alignment. -/
theorem pin_two {p : α → ι} {q : β → ι} (e : α ≃ β) (align : ∀ x, q (e x) = p x)
    (a b : α) (c d : β) (ab : a ≠ b) (cd : c ≠ d)
    (ac : q c = p a) (bd : q d = p b) :
    ∃ e' : α ≃ β, (∀ x, q (e' x) = p x) ∧ e' a = c ∧ e' b = d := by
  let f := e.trans (Equiv.swap (e a) c)
  have good (x : α) : q (f x) = p x :=
    (swap_preserves q _ _ ((align a).trans ac.symm) _).trans (align x)
  have fa : f a = c := Equiv.swap_apply_left _ _
  let g := f.trans (Equiv.swap (f b) d)
  refine ⟨g,fun x => (swap_preserves q _ _ ((good b).trans bd.symm) _).trans (good x),?_,?_⟩
  · change Equiv.swap (f b) d (f a) = c
    rw [fa,Equiv.swap_apply_of_ne_of_ne (fun eq => ab (f.injective (fa.trans eq))) cd]
  · exact Equiv.swap_apply_left _ _

omit [DecidableEq α] [DecidableEq β] in
/-- A common histogram for each of two attributes and an alignment off one
exceptional fiber determine the joint histogram on that fiber by subtraction. -/
theorem align_last_fiber {p : α → ι} {q : β → ι} {u : α → κ} {v : β → κ} (exception : ι)
    (e : α ≃ β) (d : α ≃ β) (he : ∀ x, q (e x) = p x) (hd : ∀ x, v (d x) = u x)
    (outside : ∀ x, p x ≠ exception → v (e x) = u x) :
    ∃ g : α ≃ β, (∀ x, q (g x) = p x) ∧ (∀ x, v (g x) = u x) := by
  classical
  let a (x : α) := (p x,u x)
  let b (y : β) := (q y,v y)
  have all (t : κ) : (Finset.univ.filter (fun x => u x = t)).card =
      (Finset.univ.filter (fun y => v y = t)).card :=
    fiber_card_congr d _ _ (fun x => by rw [hd])
  have rem (t : κ) : (Finset.univ.filter (fun x => u x = t ∧ p x ≠ exception)).card =
      (Finset.univ.filter (fun y => v y = t ∧ q y ≠ exception)).card := by
    apply fiber_card_congr e
    intro x
    rw [he]
    by_cases h : p x = exception
    · simp [h]
    · rw [outside x h]
  have atException (t : κ) : (Finset.univ.filter (fun x => u x = t ∧ p x = exception)).card =
      (Finset.univ.filter (fun y => v y = t ∧ q y = exception)).card := by
    have l := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun x => u x = t)
      (p := fun x => p x = exception)
    have r := Finset.card_filter_add_card_filter_not (s := Finset.univ.filter fun y => v y = t)
      (p := fun y => q y = exception)
    simp only [Finset.filter_filter] at l r
    apply Nat.add_right_cancel (m := (Finset.univ.filter (fun x => u x = t ∧ p x ≠ exception)).card)
    calc
      _ = (Finset.univ.filter (fun x => u x = t)).card := l
      _ = (Finset.univ.filter (fun y => v y = t)).card := all t
      _ = _ := r.symm.trans (congrArg (fun z => _ + z) (rem t).symm)
  have cards (pair : ι × κ) : Fintype.card {x // a x = pair} = Fintype.card {y // b y = pair} := by
    rcases pair with ⟨i,t⟩
    rw [Fintype.card_subtype,Fintype.card_subtype]
    by_cases ex : i = exception
    · subst i
      simpa [a,b,and_comm] using atException t
    · apply fiber_card_congr e
      intro x
      simp only [a,b,Prod.mk.injEq,he]
      by_cases hit : p x = i
      · rw [outside x (fun bad => ex (hit.symm.trans bad))]
      · simp [hit]
  let E pair := Fintype.equivOfCardEq (cards pair)
  exact ⟨Equiv.ofFiberEquiv E,fun x => congrArg Prod.fst (Equiv.ofFiberEquiv_map E x),
    fun x => congrArg Prod.snd (Equiv.ofFiberEquiv_map E x)⟩

end Matching
#print axioms align_last_fiber
end DeckFork
