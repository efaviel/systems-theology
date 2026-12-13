import Core.WeightedAnchorCover

/-! Nine-card reconstruction for a three-level order with two minima,
two maxima, and an event between every minimum and every maximum. -/

namespace ThreeProblems.Core.TwoByTwoAnchor

open Finset DeckFork DeckLocal.Overlaps ThreeProblems.Core.WeightedAnchors
open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny
open scoped Classical BigOperators
noncomputable section

abbrev Marks := Bool ⊕ Bool
variable {n : ℕ} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]

def NoFour {α : Type*} (r : α → α → Prop) : Prop :=
  ∀ w x y z,r w x → r x y → ¬r y z

def Common {α : Type*} (r : α → α → Prop) (l h : Bool → α) (x : α) : Prop :=
  (∀ i,r (l i) x) ∧ ∀ i,r x (h i)

private def swapAt (p i : Bool) := if p then !i else i

@[simp] private theorem twice (p i : Bool) : swapAt p (swapAt p i)=i := by
  cases p <;> cases i <;> rfl

private def chart (l h : Bool → Fin n) (p : Bool × Bool) : Marks → Fin n :=
  Sum.elim (fun i => l (swapAt p.1 i)) (fun i => h (swapAt p.2 i))

private def Seen (r : Fin n → Fin n → Prop) (a : Marks → Fin n) (x : Fin n) : Prop :=
  a (.inl false)≠a (.inl true) ∧ a (.inr false)≠a (.inr true) ∧
  (∀ i,r (a (.inl i)) x) ∧ ∀ i,r x (a (.inr i))

private def gate : Probe (Marks ⊕ Unit) := fun E A =>
  if E (.inl (.inl false)) (.inl (.inl true))=false ∧
     E (.inl (.inr false)) (.inl (.inr true))=false ∧
     (∀ i,A (.inl (.inl i)) (.inr ())=true) ∧ ∀ i,A (.inr ()) (.inl (.inr i))=true then 1 else 0

private theorem gate_value (a : Marks → Fin n) :
    rooted r gate a=∑ x : Fin n,if Seen r a x then (1:ℤ) else 0 := by
  let _ : DecidableEq Unit := fun i j => Classical.propDecidable (i=j)
  unfold rooted
  apply Fintype.sum_equiv (Equiv.funUnique Unit (Fin n)) _ _
  intro f
  let tested := decide (a (.inl false)=a (.inl true))=false ∧
    decide (a (.inr false)=a (.inr true))=false ∧
    (∀ i,decide (r (a (.inl i)) (f ()))=true) ∧ ∀ i,decide (r (f ()) (a (.inr i)))=true
  have eq : tested ↔ Seen r a (f ()) := by
    simp only [tested,Seen,decide_eq_false_iff_not,decide_eq_true_eq]
  change (if tested then (1:ℤ) else 0)=(if Seen r a (f ()) then 1 else 0)
  by_cases z : tested
  · simp only [ite_eq_left z,ite_eq_left (eq.mp z)]
  · simp only [ite_eq_right z,ite_eq_right (mt eq.mpr z)]

private theorem pair_layout {l f : Bool → Fin n} (hits : ∀ i,f i=l false ∨ f i=l true)
    (ne : f false≠f true) : ∃ p,∀ i,f i=l (swapAt p i) := by
  rcases hits false with a|a <;> rcases hits true with b|b
  · exact (ne (a.trans b.symm)).elim
  · exact ⟨false,fun i => by cases i <;> assumption⟩
  · exact ⟨true,fun i => by cases i <;> assumption⟩
  · exact (ne (a.trans b.symm)).elim

omit [DecidableRel r] in
private theorem layout (clean : NoFour r) {l h : Bool → Fin n}
    (low : ∀ x,(∀ y,¬r y x) ↔ x=l false ∨ x=l true)
    (high : ∀ x,(∀ y,¬r x y) ↔ x=h false ∨ x=h true)
    (a : Marks → Fin n) (x : Fin n) (hit : Seen r a x) : ∃ p,a=chart l h p := by
  obtain ⟨nd,nu,down,up⟩ := hit
  obtain ⟨i,li⟩ := pair_layout (l:=l) (f:=fun z => a (.inl z)) (fun z =>
    (low _).mp (fun y e => clean _ _ _ _ e (down z) (up false))) nd
  obtain ⟨j,hj⟩ := pair_layout (l:=h) (f:=fun z => a (.inr z)) (fun z =>
    (high _).mp (fun y e => clean _ _ _ _ (down false) (up z) e)) nu
  exact ⟨(i,j),funext (fun t => by cases t with | inl b => exact li b | inr b => exact hj b)⟩

omit [DecidableRel r] in
private theorem seen_chart {l h : Bool → Fin n} (dl : l false≠l true) (dh : h false≠h true)
    (p : Bool × Bool) (x : Fin n) : Seen r (chart l h p) x ↔ Common r l h x := by
  have distinct (f : Bool → Fin n) (hn : f false≠f true) (b : Bool) :
      f (swapAt b false)≠f (swapAt b true) := by
    cases b
    · exact hn
    · exact Ne.symm hn
  change (_ ∧ _ ∧ (∀ i,r (l (swapAt p.1 i)) x) ∧ ∀ i,r x (h (swapAt p.2 i))) ↔ _
  constructor
  · rintro ⟨_,_,a,b⟩
    exact ⟨fun i => by simpa only [twice] using a (swapAt p.1 i),
           fun i => by simpa only [twice] using b (swapAt p.2 i)⟩
  · rintro ⟨a,b⟩
    exact ⟨distinct l dl p.1,distinct h dh p.2,fun i => a _,fun i => b _⟩

/-- With a common intermediate event, every order on at least nine events
with the same directed nine-deck is isomorphic to the source. -/
theorem reconstruct (deck : SameDeck r s 9) (room : 9 ≤ n) (clean : NoFour r)
    (l h : Bool → Fin n) (dl : l false≠l true) (dh : h false≠h true)
    (low : ∀ x,(∀ y,¬r y x) ↔ x=l false ∨ x=l true)
    (high : ∀ x,(∀ y,¬r x y) ↔ x=h false ∨ x=h true)
    (witness : ∃ x,Common r l h x) : Nonempty (r ≃r s) := by
  classical
  let C := univ.filter (Common r l h)
  let c : ℤ := C.card
  have nc : c≠0 := by
    obtain ⟨x,hx⟩ := witness
    change (C.card : ℤ)≠0
    exact_mod_cast (card_pos.mpr (show C.Nonempty from ⟨x,mem_filter.mpr ⟨mem_univ _,hx⟩⟩)).ne'
  have chartVal (p : Bool × Bool) : rooted r gate (chart l h p)=c := by
    rw [gate_value]
    change _=(↑(univ.filter (Common r l h)).card:ℤ)
    calc
      _ = ∑ x : Fin n,if Common r l h x then (1:ℤ) else 0 := by
        apply sum_congr rfl
        intro x _
        simp only [seen_chart dl dh p x]
      _ = _ := by rw [←sum_filter]; simp
  have alternative (a : Marks → Fin n) : rooted r gate a=0 ∨ ∃ p,a=chart l h p := by
    by_cases hits : ∃ x,Seen r a x
    · obtain ⟨x,hx⟩ := hits
      exact .inr (layout clean low high a x hx)
    · left
      rw [gate_value]
      apply sum_eq_zero
      intro x _
      simp [show ¬ Seen r a x from fun hx => hits ⟨x,hx⟩]
  have shape (a : Marks → Fin n) (ha : rooted r gate a=c) : ∃ p,a=chart l h p :=
    (alternative a).resolve_left (fun hz => nc (ha.symm.trans hz))
  have cap : (selected r gate c).card ≤ 4 := by
    calc
      _ ≤ (univ.image (chart l h)).card := card_le_card (by
        intro a ha
        obtain ⟨p,hp⟩ := shape a (mem_filter.mp ha).2
        exact mem_image.mpr ⟨p,mem_univ _,hp.symm⟩)
      _ ≤ (univ : Finset (Bool×Bool)).card := card_image_le
      _ = 4 := by decide
  have covers (a : Marks → Fin n) (ha : rooted r gate a=c) : Covers r a := by
    obtain ⟨p,rfl⟩ := shape a ha
    have lmem (i : Bool) : l i∈Set.range (chart l h p) :=
      ⟨.inl (swapAt p.1 i),by simp [chart]⟩
    have hmem (i : Bool) : h i∈Set.range (chart l h p) :=
      ⟨.inr (swapAt p.2 i),by simp [chart]⟩
    intro x y e
    by_cases minimal : ∀ z,¬r z x
    · rcases (low x).mp minimal with eq|eq <;> exact .inl (eq ▸ lmem _)
    · push Not at minimal
      obtain ⟨z,zx⟩ := minimal
      have maximal : ∀ w,¬r y w := fun w => clean _ _ _ _ zx e
      rcases (high y).mp maximal with eq|eq <;> exact .inr (eq ▸ hmem _)
  have bound : Fintype.card Marks+Fintype.card Unit+(selected r gate c).card ≤ 9 := by
    have sz : Fintype.card Marks=4 := by decide
    simp only [sz,Fintype.card_unit]
    omega
  exact cover_reconstruct deck room gate nc (by decide)
    (fun a => (alternative a).imp_right (fun ⟨p,e⟩ => e ▸ chartVal p)) bound (by decide)
    covers ⟨_,chartVal (false,false)⟩

#print axioms reconstruct
end
end ThreeProblems.Core.TwoByTwoAnchor
