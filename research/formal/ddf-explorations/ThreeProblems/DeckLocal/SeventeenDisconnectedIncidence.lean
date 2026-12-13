import DeckLocal.SeventeenDisconnectedCaps

/-! The four maximal-event degree labels force exactly two incidence
patterns between their low predecessors and the exceptional points. -/

namespace DeckLocal.Seventeen.Switch

open Finset
open DDF.FrontierDiscovery.SpacetimeCausalSetReconstructionAndDiscreteness
open scoped Classical

variable {P : CausalSet (Fin 15)} [DecidableRel P.before]

theorem FourCaps.missing_pattern (c : FourCaps P) :
    ∃ a∈c.pool,∃ b∈c.pool,
    (∀ z∈c.pool,P.before z (c.cap 0) ↔ z≠a) ∧ (∀ z∈c.pool,P.before z (c.cap 1) ↔ z≠b) ∧
    ((a=b ∧ (∀ z,P.before z (c.cap 2) ↔ z=a) ∧ (∀ z,P.before z (c.cap 3) ↔ z=a)) ∨
     (a≠b ∧ (((∀ z,P.before z (c.cap 2) ↔ z=a) ∧ (∀ z,P.before z (c.cap 3) ↔ z=b)) ∨
             ((∀ z,P.before z (c.cap 2) ↔ z=b) ∧ (∀ z,P.before z (c.cap 3) ↔ z=a))))) := by
  obtain ⟨a,ha,ma⟩ := c.miss 0 (by decide)
  obtain ⟨b,hb,mb⟩ := c.miss 1 (by decide)
  obtain ⟨d,_,rd⟩ := c.unique_low 2 (by decide)
  obtain ⟨e,_,re⟩ := c.unique_low 3 (by decide)
  refine ⟨a,ha,b,hb,ma,mb,?_⟩
  have must {x : Fin 15} {i j : Fin 4} (hx : x∈c.pool) (miss : ∀z∈c.pool,P.before z (c.cap i) ↔ z≠x)
      (four : ∀l : Fin 4,l=i ∨ l=j ∨ l=2 ∨ l=3) : x=d ∨ x=e := by
    by_contra no
    apply c.at_least_two hx (b:=c.cap j)
    intro w link
    obtain ⟨l,rfl⟩ := c.all_above_miss hx miss link
    rcases four l with rfl|rfl|rfl|rfl
    · exact False.elim ((miss x hx).mp link rfl)
    · rfl
    · exact False.elim (no (.inl ((rd x).mp link)))
    · exact False.elim (no (.inr ((re x).mp link)))
  by_cases eq : a=b
  · subst b
    have both (i j : Fin 4) (partition : ∀l : Fin 4,l=0 ∨ l=1 ∨ l=i ∨ l=j) : P.before a (c.cap i) := by
      by_contra no
      apply c.at_least_two ha (b:=c.cap j)
      intro w link
      obtain ⟨l,rfl⟩ := c.all_above_miss ha ma link
      rcases partition l with rfl|rfl|rfl|rfl
      · exact False.elim ((ma a ha).mp link rfl)
      · exact False.elim ((mb a ha).mp link rfl)
      · exact False.elim (no link)
      · rfl
    have p := (rd a).mp (both 2 3 (by decide))
    have q := (re a).mp (both 3 2 (by decide))
    exact .inl ⟨rfl,p.symm ▸ rd,q.symm ▸ re⟩
  · refine .inr ⟨eq,?_⟩
    have arow := must ha ma (j:=1) (by decide)
    have brow := must hb mb (j:=0) (by decide)
    rcases arow with ad|ae <;> rcases brow with bd|be
    · exact False.elim (eq (ad.trans bd.symm))
    · exact .inl ⟨ad.symm ▸ rd,be.symm ▸ re⟩
    · exact .inr ⟨bd.symm ▸ rd,ae.symm ▸ re⟩
    · exact False.elim (eq (ae.trans be.symm))

#print axioms FourCaps.missing_pattern

end DeckLocal.Seventeen.Switch
