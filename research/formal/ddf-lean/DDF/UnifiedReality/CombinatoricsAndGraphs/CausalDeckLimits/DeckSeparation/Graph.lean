import DDF.UnifiedReality.CombinatoricsAndGraphs.CausalDeckLimits.DeckParity.ExactDeck

/-! The intrinsic undirected graph of missing comparisons. -/

namespace DeckSeparation

open DeckParity Finset

variable {t L : ℕ} {ε other : Bit}

abbrev I (t L : ℕ) (ε : Bit) := Interior t L ε
abbrev V (t : ℕ) (ε : Bit) := Vertex (Fin t) ε
abbrev E (t : ℕ) (ε : Bit) := Incidence (Fin t) ε

abbrev br (x : V t ε) : I t L ε := .inl (.inl (.inl x))
abbrev mid (i : Fin t) : I t L ε := .inl (.inl (.inr i))
abbrev inc (e : E t ε) : I t L ε := .inl (.inr (.inl e))
abbrev side (i : Fin t) (c : Bit) : I t L ε := .inl (.inr (.inr (i,c)))
abbrev arm (p : Tail t L) : I t L ε := .inr p

def Adj : I t L ε → I t L ε → Prop
  | .inl (.inl x), .inl (.inr y) => Missing x y
  | .inl (.inr y), .inl (.inl x) => Missing x y
  | .inl (.inl x), .inr q => q.val.1 = 0 ∧ Port x q.val.2
  | .inr q, .inl (.inl x) => q.val.1 = 0 ∧ Port x q.val.2
  | .inr p, .inr q => Consecutive p q
  | _, _ => False

theorem adj_comm (x y : I t L ε) : Adj x y ↔ Adj y x := by
  rcases x with (u | v) | p <;> rcases y with (u | v) | q <;> try rfl
  simp only [Adj, Consecutive, eq_comm, or_comm]

theorem adj_interpret (x y : I t L ε) :
    Adj x y ↔ (Lower x ↔ ¬Lower y) ∧
      ¬Before (.inr x) (.inr y) ∧ ¬Before (.inr y) (.inr x) := by
  rcases x with (u | v) | p <;> rcases y with (u' | v') | q <;>
    simp only [Adj, Before, Lower, Omitted] <;> try tauto
  all_goals
    try simp only [Consecutive]
    grind

def single (ht : 2 ≤ t) (i : Fin t) (c : Bit) : V t ε := by
  refine ⟨({i},c),singleton_nonempty _,fun h => ?_⟩
  have eq := congrArg Finset.card h
  simp at eq
  omega

theorem single_eq (ht : 2 ≤ t) {x : V t ε} {i : Fin t} {c : Bit} :
    x.val = ({i},c) ↔ x = single ht i c := by
  change x.val = (single ht i c : V t ε).val ↔ x = single ht i c
  exact Subtype.ext_iff.symm

def Tri (x : I t L ε) : Prop := ∃ a b c : I t L ε,
  Adj x a ∧ Adj x b ∧ Adj x c ∧ a ≠ b ∧ a ≠ c ∧ b ≠ c

def Tip (x : I t L ε) : Prop := ∀ a b : I t L ε, Adj x a → Adj x b → a = b

def Tr (f : I t L ε ≃ I t L other) := ∀ x y, Adj (f x) (f y) ↔ Adj x y

theorem Tr.symm {f : I t L ε ≃ I t L other} (h : Tr f) : Tr f.symm := by
  intro x y
  simpa using (h (f.symm x) (f.symm y)).symm

theorem Tr.tri {f : I t L ε ≃ I t L other} (h : Tr f) {x} (hx : Tri x) : Tri (f x) := by
  obtain ⟨a,b,c,ha,hb,hc,hab,hac,hbc⟩ := hx
  exact ⟨f a,f b,f c,(h _ _).2 ha,(h _ _).2 hb,(h _ _).2 hc,
    f.injective.ne hab,f.injective.ne hac,f.injective.ne hbc⟩

theorem Tr.tip {f : I t L ε ≃ I t L other} (h : Tr f) {x} (hx : Tip x) : Tip (f x) := by
  intro a b
  obtain ⟨a,rfl⟩ := f.surjective a
  obtain ⟨b,rfl⟩ := f.surjective b
  exact fun ha hb => congrArg f (hx a b ((h _ _).1 ha) ((h _ _).1 hb))

private theorem no_three {x a b : I t L ε} (cov : ∀ y, Adj x y → y = a ∨ y = b) : ¬Tri x := by
  rintro ⟨u,v,w,hu,hv,hw,ne,ne',ne''⟩
  grind

theorem inc_adj (e : E t ε) (y : I t L ε) :
    Adj (inc e) y ↔ y = br e.val.1 ∨ y = br e.val.2 := by
  rcases y with ((b | i) | (o | q)) | p <;> simp [Adj,Missing]

theorem mid_adj (i : Fin t) (y : I t L ε) :
    Adj (mid i) y ↔ y = side i 0 ∨ y = side i 1 := by
  rcases y with ((b | j) | (o | ⟨j,c⟩)) | p <;> simp [Adj,Missing,Port]
  have bit : c = 0 ∨ c = 1 := (by decide : ∀ z : Bit, z = 0 ∨ z = 1) c
  grind

theorem side_adj (ht : 2 ≤ t) (i : Fin t) (c : Bit) (y : I t L ε) :
    Adj (side i c) y ↔ y = br (single ht i c) ∨ y = mid i := by
  rcases y with ((b | j) | (o | q)) | p <;> simp [Adj,Missing,single_eq ht]

def predNode (ht : 2 ≤ t) (p : Tail t L) : I t L ε :=
  if h : p.val.1 = 0 then br (single ht p.val.2 0)
  else arm ⟨(p.val.1-1,p.val.2),by have := p.property; dsimp; omega⟩

theorem arm_adj (ht : 2 ≤ t) (p : Tail t L) (y : I t L ε) :
    Adj (arm p) y ↔ y = predNode ht p ∨
      ∃ q : Tail t L, y = arm q ∧ q.val.2 = p.val.2 ∧ q.val.1 = p.val.1+1 := by
  rcases y with ((b | j) | (o | q)) | q
  · simp [Adj,predNode,Port,single_eq ht]
    split <;> simp_all
  · simp [Adj,predNode,Port]
    split <;> simp
  · simp [Adj,predNode]
    split <;> simp
  · simp [Adj,predNode]
    split <;> simp
  · simp only [Adj, Consecutive, Sum.inr.injEq, exists_eq_left']
    by_cases hp : p.val.1 = 0
    · simp [predNode,hp,eq_comm,and_comm]
    · simp only [predNode,dite_eq_right hp,Sum.inr.injEq,Subtype.ext_iff]
      constructor
      · rintro ⟨h,lab⟩
        rcases h with h | h
        · exact .inr ⟨lab.symm,h.symm⟩
        · exact .inl (Prod.ext (by dsimp; omega) lab.symm)
      · rintro (h | ⟨lab,h⟩)
        · have e := congrArg Prod.fst h
          exact ⟨.inr (by dsimp at e ⊢; omega),(congrArg Prod.snd h).symm⟩
        · exact ⟨.inl h.symm,lab.symm⟩

theorem arm_not_tri (ht : 2 ≤ t) (p : Tail t L) : ¬Tri (arm p : I t L ε) := by
  classical
  have unique (x y : I t L ε) (hx : Adj (arm p) x) (hy : Adj (arm p) y)
      (nx : x ≠ predNode ht p) (ny : y ≠ predNode ht p) : x = y := by
    obtain ⟨a,rfl,al,ap⟩ := ((arm_adj ht p _).mp hx).resolve_left nx
    obtain ⟨b,rfl,bl,bp⟩ := ((arm_adj ht p _).mp hy).resolve_left ny
    exact congrArg Sum.inr (Subtype.ext (Prod.ext (ap.trans bp.symm) (al.trans bl.symm)))
  rintro ⟨a,b,c,ha,hb,hc,ab,ac,bc⟩
  by_cases a0 : a = predNode ht p
  · exact bc (unique b c hb hc (fun e => ab (a0.trans e.symm)) (fun e => ac (a0.trans e.symm)))
  by_cases b0 : b = predNode ht p
  · exact ac (unique a c ha hc a0 (fun e => bc (b0.trans e.symm)))
  exact ab (unique a b ha hb a0 b0)

theorem tri_branch (ht : 2 ≤ t) {x : I t L ε} (hx : Tri x) :
    ∃ b : V t ε, x = br b := by
  rcases x with ((b | i) | (e | ⟨i,c⟩)) | p
  · exact ⟨b,rfl⟩
  · exact (no_three (fun y h => (mid_adj i y).1 h) hx).elim
  · exact (no_three (fun y h => (inc_adj e y).1 h) hx).elim
  · exact (no_three (fun y h => (side_adj ht i c y).1 h) hx).elim
  · exact (arm_not_tri ht p hx).elim

end DeckSeparation

