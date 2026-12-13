import DeckFork.SeventeenAnchorTwoOrbits

/-! Two moving orbits and one fixed vertex. A three-chain either puts
the fixed vertex at an extreme of the whole order or cuts the order into
two antichains with all comparisons through the fixed vertex. -/

namespace DeckFork.SeventeenAnchor.FixedOrbit
variable {I : Type} [Fintype I]
abbrev Carrier (I : Type) := Option (Bool × I)
abbrev Relation (I : Type) := Carrier I→Carrier I→Prop

def Acts (r : Relation I) := ∀ b i j,∃ e : r ≃r r,e (some (b,i))=some (b,j) ∧ e none=none
def Flat (r : Relation I) := ∀x y z,r x y → ¬r y z
def Least (r : Relation I) := ∀ b i,r none (some (b,i))
def Greatest (r : Relation I) := ∀ b i,r (some (b,i)) none
def Between (r : Relation I) (b : Bool) := ∀ i,r (some (b,i)) none ∧ r none (some (!b,i))

omit [Fintype I] in
private theorem equivariant {r : Relation I} (act : Acts r) (b : Bool) (i j : I) :
    (r none (some (b,i)) ↔ r none (some (b,j))) ∧ (r (some (b,i)) none ↔ r (some (b,j)) none) := by
  obtain ⟨e,h,fixed⟩ := act b i j
  exact ⟨by simpa only [h,fixed] using (e.map_rel_iff (a:=none) (b:=some (b,i))).symm,
    by simpa only [h,fixed] using (e.map_rel_iff (a:=some (b,i)) (b:=none)).symm⟩

theorem independent {r : Relation I} (irr : ∀x,¬r x x) (tr : ∀{x y z},r x y → r y z → r x z)
    (act : Acts r) (b : Bool) (i j : I) : ¬r (some (b,i)) (some (b,j)) := by
  obtain ⟨e,hit,_⟩ := act b i j
  exact hit ▸ TwoOrbits.incomparable_image irr tr e (some (b,i))

private theorem covers {a b : Bool} (diff : a≠b) (c : Bool) : c=a ∨ c=b := by
  cases a <;> cases b <;> cases c <;> simp_all

/-- Every strict order with two transitive moving orbits and one fixed
vertex satisfies one of these four alternatives. -/
theorem alternatives {r : Relation I} (irr : ∀x,¬r x x) (tr : ∀{x y z},r x y → r y z → r x z)
    (act : Acts r) : Flat r ∨ Least r ∨ Greatest r ∨ ∃b,Between r b := by
  classical
  by_cases flat : Flat r
  · exact Or.inl flat
  right
  have ex : ∃x y z,r x y ∧ r y z := by simpa [Flat] using flat
  obtain ⟨x,y,z,xy,yz⟩ := ex
  have distinct {b c : Bool} {i j : I} (h : r (some (b,i)) (some (c,j))) : b≠c := by
    rintro rfl
    exact independent irr tr act _ _ _ h
  rcases x with _|⟨b,i⟩ <;> rcases y with _|⟨c,j⟩ <;> rcases z with _|⟨d,k⟩
  · exact (irr _ xy).elim
  · exact (irr _ xy).elim
  · exact (irr _ (tr xy yz)).elim
  · left
    intro a t
    rcases covers (distinct yz) a with rfl|rfl
    · exact (equivariant act _ _ _).1.1 xy
    · exact (equivariant act _ _ _).1.1 (tr xy yz)
  · exact (irr _ yz).elim
  · right; right
    refine ⟨b,fun t => ⟨(equivariant act _ _ _).2.1 xy,?_⟩⟩
    have diff := distinct (tr xy yz)
    have opposite : d=(!b) := by cases d <;> cases b <;> simp_all
    rw [←opposite]
    exact (equivariant act _ _ _).1.1 yz
  · right; left
    intro a t
    rcases covers (distinct xy) a with rfl|rfl
    · exact (equivariant act _ _ _).2.1 (tr xy yz)
    · exact (equivariant act _ _ _).2.1 yz
  · have bad := covers (distinct xy) d
    exact bad.elim (fun h => (distinct (tr xy yz) h.symm).elim) (fun h => (distinct yz h.symm).elim)

def rank (b : Bool) : Carrier I→ℕ
  | none => 1
  | some (c,_) => if c=b then 0 else 2

theorem between_relation {r : Relation I} (irr : ∀x,¬r x x) (tr : ∀{x y z},r x y → r y z → r x z)
    (act : Acts r) (b : Bool) (split : Between r b) (v w : Carrier I) :
    r v w ↔ rank b v<rank b w := by
  have low (i) := (split i).1
  have high (i) := (split i).2
  have across (i j : I) := tr (low i) (high j)
  have notLow (i : I) : ¬r none (some (b,i)) := fun h => irr _ (tr h (low i))
  have notHigh (i : I) : ¬r (some (!b,i)) none := fun h => irr _ (tr (high i) h)
  have notAcross (i j : I) : ¬r (some (!b,j)) (some (b,i)) := fun h => irr _ (tr h (across i j))
  have noSame := independent irr tr act
  cases b <;> rcases v with _|⟨(_|_),i⟩ <;> rcases w with _|⟨(_|_),j⟩ <;>
    simp_all [rank]

#print axioms alternatives
#print axioms between_relation
end DeckFork.SeventeenAnchor.FixedOrbit

