import DeckLocal.IdealSwitch

/-! If just two principal ideals can be incomparable, all incidence outside
those columns is fixed. A single exclusive member of one of them leaves
at most one rectangle switch even when the other exclusive set is large. -/

namespace DeckLocal.Ideal

open DDF.FrontierDiscovery.CausalSetGlobalMinimalityAndFourEventInvariants

variable {α : Type*} {r s : α → α → Prop} {a b c d : α}

def ComparableOutside (r : α → α → Prop) (c d : α) : Prop :=
  ∀ y, y ≠ c → y ≠ d → ComparableIdeal r y

def SingleExclusive (r : α → α → Prop) (c d : α) : Prop :=
  ∀ i j, r i d → ¬r i c → r j d → ¬r j c → i=j

private theorem lost_gets_another [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (cards : (Finset.univ.filter p).card = (Finset.univ.filter q).card) {i : α}
    (yes : p i) (no : ¬q i) : ∃ z, q z ∧ ¬p z := by
  classical
  by_contra none
  push Not at none
  exact no ((equal_pred_of_sub none cards.symm i).mpr yes)

private theorem opposite_cell [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (cards : (Finset.univ.filter p).card = (Finset.univ.filter q).card)
    {i j : α} (yes : p i) (no : ¬q i) (away : ∀ z, z≠i → z≠j → (p z ↔ q z)) :
    q j ∧ ¬p j := by
  classical
  obtain ⟨z,hq,hp⟩ := lost_gets_another cards yes no
  by_cases eqn : z=j
  · exact eqn ▸ ⟨hq,hp⟩
  have zi : z ≠ i := fun e => hp (e ▸ yes)
  exact (hp ((away z zi eqn).mpr hq)).elim

private theorem one_cell [Fintype α] {p q : α → Prop} [DecidablePred p] [DecidablePred q]
    (cards : (Finset.univ.filter p).card = (Finset.univ.filter q).card)
    (i : α) (away : ∀ z, z ≠ i → (p z ↔ q z)) (x : α) : p x ↔ q x := by
  classical
  by_cases cx : x=i
  · subst x
    constructor
    · intro yes
      by_contra no
      obtain ⟨z,hq,hp⟩ := lost_gets_another cards yes no
      exact hp ((away z (fun e => hp (e ▸ yes))).mpr hq)
    · intro yes
      by_contra no
      obtain ⟨z,hp,hq⟩ := lost_gets_another cards.symm yes no
      exact hq ((away z (fun e => hq (e ▸ yes))).mp hp)
  exact away x cx

theorem comparable_rows_agree (sq : Crossing r a b c d) (comp : ComparableOutside r c d)
    {y : α} (yc : y ≠ c) (yd : y ≠ d) : r a y ↔ r b y := by
  constructor
  · intro ha
    rcases comp y yc yd d with lo | hi
    · exact lo b sq.bd
    · exact (sq.ad (hi a ha)).elim
  · intro hb
    rcases comp y yc yd c with lo | hi
    · exact lo a sq.ac
    · exact (sq.bc (hi b hb)).elim

theorem minority_alternatives [Fintype α] [DecidableRel r] [DecidableRel s]
    (outgoing : ∀ x, outDeg r x = outDeg s x) (incoming : ∀ x, inDeg r x = inDeg s x)
    (outside : ∀ x y, y ≠ c → y ≠ d → (r x y ↔ s x y)) (single : SingleExclusive r c d) :
    (∀ x y, r x y ↔ s x y) ∨
      ∃ a b, Crossing r a b c d ∧ Crossing s a b d c ∧ AgreeOff r s a b c d := by
  classical
  let A := Finset.univ.filter (fun x => r x d)
  let B := Finset.univ.filter (fun x => s x d)
  have memR (x) : x∈A ↔ r x d := by simp [A]
  have memS (x) : x∈B ↔ s x d := by simp [B]
  have cards : A.card = B.card := incoming d
  have rowEq (x : α) (eqn : r x d ↔ s x d) := one_cell (outgoing x) c (fun z zc => by
    by_cases zd : z=d
    · exact zd ▸ eqn
    · exact outside x z zc zd)
  by_cases equal : A=B
  · left
    intro x
    have mem : x∈A ↔ x∈B := by rw [equal]
    exact rowEq x ((memR x).symm.trans (mem.trans (memS x)))
  right
  have ns : ¬A ⊆ B := fun sub => equal (Finset.eq_of_subset_of_card_le sub cards.ge)
  obtain ⟨b,rb,nsb⟩ := Finset.not_subset.mp ns
  have loss (x) (h1 : x∈A) (h2 : x∉B) : s x c ∧ ¬r x c :=
    opposite_cell (outgoing x) ((memR x).mp h1) (fun h => h2 ((memS x).mpr h))
      (fun z nd nc => outside x z nc nd)
  have minus : A \ B = {b} := by
    ext z
    simp only [Finset.mem_sdiff,Finset.mem_singleton]
    constructor
    · rintro ⟨rz,nz⟩
      exact single z b ((memR z).mp rz) (loss z rz nz).2 ((memR b).mp rb) (loss b rb nsb).2
    · rintro rfl
      exact ⟨rb,nsb⟩
  have addCard : (B \ A).card=1 := (Finset.card_sdiff_comm cards.symm).trans (by simp [minus])
  obtain ⟨a,plus⟩ := Finset.card_eq_one.mp addCard
  have ha : a∈B \ A := plus ▸ Finset.mem_singleton_self _
  obtain ⟨sa,nra⟩ := Finset.mem_sdiff.mp ha
  have sad := (memS a).mp sa
  have nad : ¬r a d := fun h => nra ((memR a).mpr h)
  have gain := opposite_cell (outgoing a).symm sad nad (j:=c)
    (fun z nd nc => (outside a z nc nd).symm)
  refine ⟨a,b,⟨gain.1,(memR b).mp rb,nad,(loss b rb nsb).2⟩,
    ⟨sad,(loss b rb nsb).1,gain.2,fun h => nsb ((memS b).mpr h)⟩,?_⟩
  intro x y off
  rcases off with ⟨xa,xb⟩|⟨yc,yd⟩
  · apply rowEq x _ y
    constructor
    · intro yes
      by_contra no
      have m : x∈A \ B := Finset.mem_sdiff.mpr ⟨(memR x).mpr yes,fun z => no ((memS x).mp z)⟩
      exact xb (Finset.mem_singleton.mp (minus ▸ m))
    · intro yes
      by_contra no
      have m : x∈B \ A := Finset.mem_sdiff.mpr ⟨(memS x).mpr yes,fun z => no ((memR x).mp z)⟩
      exact xa (Finset.mem_singleton.mp (plus ▸ m))
  · exact outside x y yc yd

theorem single_reverse_of_equal_degrees [Fintype α] [DecidableRel r]
    (sq : Crossing r a b c d) (single : SingleExclusive r c d)
    (eqn : inDeg r c = inDeg r d) : SingleExclusive r d c := by
  classical
  let C:=Finset.univ.filter (fun x => r x c)
  let D:=Finset.univ.filter (fun x => r x d)
  have memC (x) : x∈C ↔ r x c := by simp [C]
  have memD (x) : x∈D ↔ r x d := by simp [D]
  have dc : D \ C = {b} := by
    ext x
    simp only [Finset.mem_sdiff,memC,memD,Finset.mem_singleton]
    constructor
    · rintro ⟨xd,xc⟩
      exact single x b xd xc sq.bd sq.bc
    · rintro rfl
      exact ⟨sq.bd,sq.bc⟩
  have card : (C \ D).card ≤ 1 := le_of_eq ((Finset.card_sdiff_comm (show C.card=D.card from eqn)).trans
    (by simp [dc]))
  intro i j ic id jc jd
  apply Finset.card_le_one.mp card
  · exact Finset.mem_sdiff.mpr ⟨(memC i).mpr ic,fun h => id ((memD i).mp h)⟩
  · exact Finset.mem_sdiff.mpr ⟨(memC j).mpr jc,fun h => jd ((memD j).mp h)⟩

theorem only_from_two_exclusive (sq : Crossing r a b c d) (outside : ComparableOutside r c d)
    (pos : SingleExclusive r d c) (neg : SingleExclusive r c d) : OnlyCrossing r a b c d := by
  classical
  intro i j u v h
  have uv : u=c ∨ u=d := by
    by_contra miss
    obtain ⟨uc,ud⟩ : u≠c ∧ u≠d := not_or.mp miss
    rcases outside u uc ud v with le | ge
    · exact h.bc (le j h.bd)
    · exact h.ad (ge i h.ac)
  have vu : v=c ∨ v=d := by
    by_contra miss
    obtain ⟨vc,vd⟩ : v≠c ∧ v≠d := not_or.mp miss
    rcases outside v vc vd u with le | ge
    · exact h.ad (le i h.ac)
    · exact h.bc (ge j h.bd)
  rcases uv with rfl | rfl <;> rcases vu with rfl | rfl
  · exact (h.cols rfl).elim
  · exact Or.inl ⟨pos i a h.ac h.ad sq.ac sq.ad,neg j b h.bd h.bc sq.bd sq.bc,rfl,rfl⟩
  · exact Or.inr ⟨neg i b h.ac h.ad sq.bd sq.bc,pos j a h.bd h.bc sq.ac sq.ad,rfl,rfl⟩
  · exact (h.cols rfl).elim

#print axioms minority_alternatives
#print axioms only_from_two_exclusive

end DeckLocal.Ideal

