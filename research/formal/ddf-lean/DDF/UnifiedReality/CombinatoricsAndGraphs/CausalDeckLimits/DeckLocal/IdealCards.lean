import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckLocal.IdealSquare

/-! Counting the four-element subsets that induce two disjoint chains. -/

namespace DeckLocal.Ideal

variable {α : Type*} [DecidableEq α] {r : α → α → Prop} {a b c d : α}

def support (a b c d : α) : Finset α := {a,b,c,d}

theorem Crossing.support_card (h : Crossing r a b c d)
    (irr : ∀ x, ¬r x x) (tr : ∀ {x y z}, r x y → r y z → r x z) :
    (support a b c d).card=4 := by
  obtain ⟨ac,ad,bc,bd⟩ := h.disjoint irr tr
  simp [support,h.rows,h.cols,ac,ad,bc,bd]

theorem Crossing.edges_on_support (h : Crossing r a b c d)
    (irr : ∀ x, ¬r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    {x y : α} (hx : x∈support a b c d) (hy : y∈support a b c d) :
    r x y ↔ (x=a ∧ y=c) ∨ (x=b ∧ y=d) := by
  have ab : ¬r a b := fun e => h.ad (tr e h.bd)
  have ba : ¬r b a := fun e => h.bc (tr e h.ac)
  have ca : ¬r c a := fun e => irr a (tr h.ac e)
  have da : ¬r d a := fun e => ba (tr h.bd e)
  have cb : ¬r c b := fun e => ab (tr h.ac e)
  have db : ¬r d b := fun e => irr b (tr h.bd e)
  have cd : ¬r c d := fun e => h.ad (tr h.ac e)
  have dc : ¬r d c := fun e => h.bc (tr h.bd e)
  constructor
  · intro e
    simp only [support,Finset.mem_insert,Finset.mem_singleton] at hx hy
    rcases hx with rfl|rfl|rfl|rfl <;> rcases hy with rfl|rfl|rfl|rfl <;>
      first | exact Or.inl ⟨rfl,rfl⟩ | exact Or.inr ⟨rfl,rfl⟩ |
        exact (irr _ e).elim | exact (ab e).elim | exact (ba e).elim |
        exact (h.ad e).elim | exact (h.bc e).elim | exact (ca e).elim |
        exact (da e).elim | exact (cb e).elim | exact (db e).elim |
        exact (cd e).elim | exact (dc e).elim
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact h.ac
    · exact h.bd

theorem Crossing.orientation (h : Crossing r a b c d)
    (irr : ∀ x, ¬r x x) (tr : ∀ {x y z}, r x y → r y z → r x z)
    {i j u v : α} (other : Crossing r i j u v) (eqn : support i j u v = support a b c d) :
    (i=a ∧ j=b ∧ u=c ∧ v=d) ∨ (i=b ∧ j=a ∧ u=d ∧ v=c) := by
  have hi : i∈support a b c d := eqn ▸ (show i∈support i j u v by simp [support])
  have hj : j∈support a b c d := eqn ▸ (show j∈support i j u v by simp [support])
  have hu : u∈support a b c d := eqn ▸ (show u∈support i j u v by simp [support])
  have hv : v∈support a b c d := eqn ▸ (show v∈support i j u v by simp [support])
  rcases (h.edges_on_support irr tr hi hu).mp other.ac with ⟨ia,uc⟩|⟨ib,ud⟩ <;>
    rcases (h.edges_on_support irr tr hj hv).mp other.bd with ⟨ja,vc⟩|⟨jb,vd⟩
  · exact (other.rows (ia.trans ja.symm)).elim
  · exact Or.inl ⟨ia,jb,uc,vd⟩
  · exact Or.inr ⟨ib,ja,ud,vc⟩
  · exact (other.rows (ib.trans jb.symm)).elim

/-- The ordinary four-element subsets inducing the directed order consisting
of two disjoint two-element chains. Each subset is counted once. -/
noncomputable def twoChainCards [Fintype α] (r : α → α → Prop) : Finset (Finset α) := by
  classical
  exact (Finset.univ.powersetCard 4).filter (fun U =>
    ∃ a b c d, Crossing r a b c d ∧ support a b c d = U)

theorem Crossing.card_mem [Fintype α] (h : Crossing r a b c d)
    (irr : ∀ x, ¬r x x) (tr : ∀ {x y z}, r x y → r y z → r x z) :
    support a b c d ∈ twoChainCards r := by
  classical
  exact Finset.mem_filter.mpr ⟨Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _,h.support_card irr tr⟩,
    a,b,c,d,h,rfl⟩

theorem atMostOne_of_card [Fintype α] (irr : ∀ x, ¬r x x)
    (tr : ∀ {x y z}, r x y → r y z → r x z) (small : (twoChainCards r).card ≤ 1) :
    AtMostOneCrossing r := by
  intro a b c d h i j u v other
  apply h.orientation irr tr other
  exact Finset.card_le_one.mp small _ (other.card_mem irr tr) _ (h.card_mem irr tr)

end DeckLocal.Ideal
