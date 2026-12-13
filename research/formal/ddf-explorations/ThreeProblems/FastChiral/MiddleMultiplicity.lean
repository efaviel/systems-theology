import DeckLocal.Transfer

namespace FastChiral.Multiplicity

open DDF.UnifiedReality.CombinatoricsAndGraphs.OpenCombinatoricsCausalDecksAndKemeny

/-- The two roots have d distinct common successors, each with a successor. -/
def branching {V : Type*} (r : V → V → Prop) (d : Nat) : Prop :=
  ∃ x y : V, x≠y ∧ ∃ m : Fin d ↪ V, ∃ z : Fin d → V,
    ∀ i, r x (m i) ∧ r y (m i) ∧ r (m i) (z i)

private theorem forward {n k d : Nat} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s k) (kn : k≤n) (size : 2+2*d≤k) (yes : branching r d) : branching s d := by
  classical
  obtain ⟨x,y,ne,m,z,arr⟩ := yes
  let mids := Finset.univ.map m
  let ends := Finset.univ.image z
  let S := insert x (insert y (mids ∪ ends))
  have small : S.card ≤ k := by
    have c := Finset.card_insert_le x (insert y (mids ∪ ends))
    have e := Finset.card_insert_le y (mids ∪ ends)
    have f := Finset.card_union_le mids ends
    have g := Finset.card_image_le (s:=(Finset.univ : Finset (Fin d))) (f:=z)
    have sm : mids.card=d := by simp [mids]
    change (insert x (insert y (mids ∪ ends))).card≤k
    have se : ends.card≤d := by simpa [ends] using g
    omega
  obtain ⟨p,hp⟩ := DeckLocal.local_perm h kn S small
  have xm : x∈S := by simp [S]
  have ym : y∈S := by simp [S]
  have mm (i) : m i∈S := by simp [S,mids]
  have zm (i) : z i∈S := by simp [S,ends]
  refine ⟨p x,p y,p.injective.ne ne,m.trans p.toEmbedding,p ∘ z,fun i => ?_⟩
  exact ⟨(hp _ xm _ (mm i)).mpr (arr i).1,(hp _ ym _ (mm i)).mpr (arr i).2.1,
    (hp _ (mm i) _ (zm i)).mpr (arr i).2.2⟩

theorem observed {n k d : Nat} {r s : Fin n → Fin n → Prop} [DecidableRel r] [DecidableRel s]
    (h : SameDeck r s k) (kn : k≤n) (size : 2+2*d≤k) : branching r d ↔ branching s d :=
  ⟨forward h kn size,forward (DeckLocal.sameDeck_symm h) kn size⟩

private theorem mapped {V W : Type*} {r : V → V → Prop} {s : W → W → Prop}
    (e : r ≃r s) {d : Nat} (h : branching r d) : branching s d := by
  obtain ⟨x,y,ne,m,z,arr⟩ := h
  exact ⟨e x,e y,e.injective.ne ne,m.trans e.toEquiv.toEmbedding,e ∘ z,
    fun i => ⟨e.map_rel_iff.mpr (arr i).1,e.map_rel_iff.mpr (arr i).2.1,e.map_rel_iff.mpr (arr i).2.2⟩⟩

inductive Level (L M U : Type*) where
  | low (x : L)
  | mid (x : M)
  | high (x : U)

variable {L M U : Type*}

def layered (lo : L → M → Prop) (hi : M → U → Prop) (B : L → U → Prop) :
    Level L M U → Level L M U → Prop
  | .low a,.mid m => lo a m
  | .mid m,.high b => hi m b
  | .low a,.high b => B a b
  | _,_ => False

/-- Two distinct extrema share at least d distinct middle neighbours. -/
def repeated (lo : L → M → Prop) (d : Nat) : Prop :=
  ∃ x y : L, x≠y ∧ ∃ m : Fin d ↪ M, ∀ i,lo x (m i) ∧ lo y (m i)

private theorem chain {lo : L → M → Prop} {hi : M → U → Prop} {B : L → U → Prop}
    {x y z : Level L M U} (a : layered lo hi B x y) (b : layered lo hi B y z) :
    ∃ l m u, x = .low l ∧ y = .mid m ∧ z = .high u := by
  cases x <;> cases y <;> cases z <;> simp_all [layered]

private theorem reads {lo : L → M → Prop} {hi : M → U → Prop} {B : L → U → Prop}
    {d : Nat} (nonzero : 0<d) (top : ∀ m,∃ u,hi m u) :
    branching (layered lo hi B) d ↔ repeated lo d := by
  constructor
  · rintro ⟨x,y,ne,m,z,arr⟩
    let i : Fin d := ⟨0,nonzero⟩
    obtain ⟨a,_,_,rfl,_,_⟩ := chain (arr i).1 (arr i).2.2
    obtain ⟨b,_,_,rfl,_,_⟩ := chain (arr i).2.1 (arr i).2.2
    have mids (j : Fin d) : ∃ m' : M,m j=.mid m' := by
      obtain ⟨_,m',_,_,eq,_⟩ := chain (arr j).1 (arr j).2.2
      exact ⟨m',eq⟩
    choose w hw using mids
    have inj : Function.Injective w := by
      intro j k eq
      apply m.injective
      rw [hw j,hw k,eq]
    refine ⟨a,b,fun e => ne (congrArg Level.low e),⟨w,inj⟩,fun j => ?_⟩
    have one := (arr j).1
    have two := (arr j).2.1
    rw [hw j] at one two
    exact ⟨one,two⟩
  · rintro ⟨a,b,ne,m,arr⟩
    choose z hz using top
    let mid : M ↪ Level L M U := ⟨Level.mid,fun _ _ => Level.mid.inj⟩
    exact ⟨.low a,.low b,fun e => ne (Level.low.inj e),m.trans mid,fun i => .high (z (m i)),
      fun i => ⟨(arr i).1,(arr i).2,hz (m i)⟩⟩

private def reverse (lo : L → M → Prop) (hi : M → U → Prop) (B : L → U → Prop) :
    Function.swap (layered lo hi B) ≃r layered (Function.swap hi) (Function.swap lo) (Function.swap B) where
  toFun
    | .low a => .high a
    | .mid m => .mid m
    | .high b => .low b
  invFun
    | .low b => .high b
    | .mid m => .mid m
    | .high a => .low a
  left_inv x := by cases x <;> rfl
  right_inv x := by cases x <;> rfl
  map_rel_iff' := by intro a b; cases a <;> cases b <;> rfl

/-- A self-dual nine-deck distinguishes the multiplicities 1, 2 and 3 of
parallel edge labels in either extremal incidence system, even when the
transitive outer comparisons vary arbitrarily. -/
theorem bothEnds {n d : Nat} {r : Fin n → Fin n → Prop} [DecidableRel r]
    {lo : L → M → Prop} {hi : M → U → Prop} {B : L → U → Prop}
    (e : r ≃r layered lo hi B) (deck : SameDeck r (Function.swap r) 9)
    (nfit : 9≤n) (dpos : 0<d) (dfit : d≤3)
    (top : ∀ m,∃ u,hi m u) (bottom : ∀ m,∃ l,lo l m) :
    repeated lo d ↔ repeated (Function.swap hi) d := by
  let er : Function.swap r ≃r Function.swap (layered lo hi B) :=
    ⟨e.toEquiv,fun {_ _} => e.map_rel_iff⟩
  let f := er.trans (reverse lo hi B)
  exact (reads (B:=B) dpos top).symm.trans ((Iff.intro (mapped e.symm) (mapped e)).trans
    ((observed deck nfit (by omega : 2+2*d≤9)).trans ((Iff.intro (mapped f) (mapped f.symm)).trans
      (reads dpos bottom))))

#print axioms observed
#print axioms bothEnds

end FastChiral.Multiplicity
