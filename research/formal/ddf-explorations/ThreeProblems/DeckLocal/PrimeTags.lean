import Mathlib.Data.Finset.Card
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic

/-! Port recognition in a substitution of finite binary relations.
For strict orders the children carry their original induced orders. -/

namespace DeckLocal.Prime

variable {I A : Type*} {H : I → I → Prop} {r : A → A → Prop}

/-- Vertices inside a module have identical directed relations to each exterior vertex. -/
def IsModule (H : I → I → Prop) (S : Set I) : Prop :=
  ∀ a ∈ S, ∀ b ∈ S, ∀ z ∉ S, (H a z ↔ H b z) ∧ (H z a ↔ H z b)

def IsPrime (H : I → I → Prop) : Prop :=
  ∀ S : Set I, IsModule H S → S.Subsingleton ∨ S = Set.univ

def IsCopy (H : I → I → Prop) (r : A → A → Prop) (e : I → A) : Prop :=
  ∀ i j, r (e i) (e j) ↔ H i j

/-- An onto port assignment whose distinct fibers interact through the quotient. -/
structure Substitution (H : I → I → Prop) (r : A → A → Prop) where
  port : A → I
  onto : Function.Surjective port
  cross : ∀ {x y}, port x ≠ port y → (r x y ↔ H (port x) (port y))

/-- No single child supports an induced copy of the entire quotient. -/
def FreeChildren (P : Substitution H r) : Prop :=
  ∀ (e : I ↪ A), IsCopy H r e → ∀ i, ¬∀ j, P.port (e j) = i

/-- A point in port i is recognized by its relations to representatives
of every port other than i. Representatives themselves are permitted. -/
def HasTag (H : I → I → Prop) (r : A → A → Prop) (e : I → A) (x : A) (i : I) : Prop :=
  ∀ j, j ≠ i → (r x (e j) ↔ H i j) ∧ (r (e j) x ↔ H j i)

theorem representative_tag (e : I → A) (he : IsCopy H r e) (i : I) :
    HasTag H r e (e i) i :=
  fun j _ => ⟨he i j, he j i⟩

private theorem pair_not_univ [Fintype I] (large : 2 < Fintype.card I) (i j : I) :
    ({i,j} : Set I) ≠ Set.univ := by
  classical
  intro h
  have incl : (Finset.univ : Finset I) ⊆ {i,j} := by
    intro z _
    have hz : z ∈ ({i,j} : Set I) := h.symm ▸ Set.mem_univ z
    simpa using hz
  have le := Finset.card_le_card incl
  by_cases same : i = j
  · subst j
    simp only [Finset.card_univ, Finset.insert_eq_of_mem, Finset.mem_singleton_self,
      Finset.card_singleton] at le
    omega
  · exact (Nat.not_le_of_lt large) (by simpa [same] using le)

/-- Two different tags would make the two corresponding ports a module. -/
theorem tag_unique [Fintype I] (prime : IsPrime H) (large : 2 < Fintype.card I)
    {e : I → A} {x : A} {i j : I} (hi : HasTag H r e x i) (hj : HasTag H r e x j) : i = j := by
  classical
  by_contra neq
  have modPair : IsModule H {i,j} := by
    intro a ha b hb z hz
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb hz
    have zi : z ≠ i := fun eq => hz (Or.inl eq)
    have zj : z ≠ j := fun eq => hz (Or.inr eq)
    have left := (hi z zi).1.symm.trans (hj z zj).1
    have right := (hi z zi).2.symm.trans (hj z zj).2
    rcases ha with rfl | rfl <;> rcases hb with rfl | rfl <;>
      first | exact ⟨Iff.rfl,Iff.rfl⟩ | exact ⟨left,right⟩ | exact ⟨left.symm,right.symm⟩
  rcases prime {i,j} modPair with sub | full
  · exact neq (sub (by simp) (by simp))
  · exact pair_not_univ large i j full

/-- The preimage of a child under an induced embedding is a quotient module. -/
theorem fiber_module (P : Substitution H r) (e : I ↪ A) (he : IsCopy H r e) (i : I) :
    IsModule H {a | P.port (e a) = i} := by
  intro a ha b hb z hz
  change P.port (e a) = i at ha
  change P.port (e b) = i at hb
  change P.port (e z) ≠ i at hz
  have az : P.port (e a) ≠ P.port (e z) := ha ▸ hz.symm
  have bz : P.port (e b) ≠ P.port (e z) := hb ▸ hz.symm
  constructor
  · calc H a z ↔ r (e a) (e z) := (he a z).symm
         _ ↔ H (P.port (e a)) (P.port (e z)) := P.cross az
         _ ↔ H (P.port (e b)) (P.port (e z)) := by rw [ha,hb]
         _ ↔ r (e b) (e z) := (P.cross bz).symm
         _ ↔ H b z := he b z
  · calc H z a ↔ r (e z) (e a) := (he z a).symm
         _ ↔ H (P.port (e z)) (P.port (e a)) := P.cross az.symm
         _ ↔ H (P.port (e z)) (P.port (e b)) := by rw [ha,hb]
         _ ↔ r (e z) (e b) := (P.cross bz.symm).symm
         _ ↔ H z b := he z b

theorem port_injective (P : Substitution H r) (prime : IsPrime H) (free : FreeChildren P)
    (e : I ↪ A) (he : IsCopy H r e) : Function.Injective (fun i => P.port (e i)) := by
  intro a b eq
  rcases prime _ (fiber_module P e he (P.port (e a))) with small | all
  · exact small rfl eq.symm
  · apply False.elim
    apply free e he (P.port (e a))
    intro j
    exact Set.eq_univ_iff_forall.mp all j

/-- Any labeled copy of a prime quotient in a substitution with quotient-free
children meets all children once. Its labeling may permute the quotient. -/
theorem anchored_substitution [Finite I] (P : Substitution H r) (prime : IsPrime H)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (e : I ↪ A) (he : IsCopy H r e) :
    ∃ Q : Substitution H r, ∀ i, Q.port (e i) = i := by
  classical
  let f : I → I := fun i => P.port (e i)
  have inj : Function.Injective f := port_injective P prime free e he
  let σ : I ≃ I := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  have sigma_port (i : I) : σ i = P.port (e i) := rfl
  have preserves (i j : I) : H (σ i) (σ j) ↔ H i j := by
    by_cases eq : i=j
    · subst j
      exact iff_of_false (hirr _) (hirr _)
    · exact (P.cross (fun h => eq (inj h))).symm.trans (he i j)
  let Q : Substitution H r := {
    port := fun x => σ.symm (P.port x)
    onto := σ.symm.surjective.comp P.onto
    cross := by
      intro x y nxy
      have pxy : P.port x ≠ P.port y := fun h => nxy (congrArg σ.symm h)
      exact (P.cross pxy).trans (by simpa using preserves (σ.symm (P.port x)) (σ.symm (P.port y))) }
  refine ⟨Q,?_⟩
  intro i
  change σ.symm (P.port (e i)) = i
  rw [←sigma_port,Equiv.symm_apply_apply]

theorem port_has_tag (P : Substitution H r) (e : I → A)
    (anchor : ∀ i, P.port (e i) = i) (x : A) : HasTag H r e x (P.port x) := by
  intro j hj
  have nxy : P.port x ≠ P.port (e j) := by rw [anchor]; exact hj.symm
  simpa [anchor] using And.intro (P.cross nxy) (P.cross nxy.symm)

/-- The one-point and two-point extension rules hold around every induced
copy of H in the input order, including copies with a different port labeling. -/
theorem local_rules [Fintype I] (P : Substitution H r) (prime : IsPrime H)
    (large : 2 < Fintype.card I) (free : FreeChildren P) (hirr : ∀ i, ¬H i i)
    (e : I ↪ A) (he : IsCopy H r e) :
    (∀ x, ∃ i, HasTag H r e x i) ∧
      ∀ x y i j, HasTag H r e x i → HasTag H r e y j → i ≠ j → (r x y ↔ H i j) := by
  obtain ⟨Q,anchor⟩ := anchored_substitution P prime free hirr e he
  refine ⟨fun x => ⟨_,port_has_tag Q e anchor x⟩,?_⟩
  intro x y i j hx hy distinct
  have ix := tag_unique prime large hx (port_has_tag Q e anchor x)
  have jy := tag_unique prime large hy (port_has_tag Q e anchor y)
  subst i
  subst j
  exact Q.cross distinct

theorem exists_copy (P : Substitution H r) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x) :
    ∃ e : I ↪ A, IsCopy H r e := by
  classical
  let a : I → A := fun i => Classical.choose (P.onto i)
  have section_eq (i : I) : P.port (a i) = i := Classical.choose_spec (P.onto i)
  let e : I ↪ A := ⟨a,(show Function.LeftInverse P.port a from section_eq).injective⟩
  refine ⟨e,?_⟩
  intro i j
  change r (a i) (a j) ↔ H i j
  by_cases same : i=j
  · subst j
    exact iff_of_false (irr _) (hirr _)
  · have diff : P.port (a i) ≠ P.port (a j) := by simpa only [section_eq] using same
    simpa only [section_eq] using P.cross diff

/-- All representatives see an exterior vertex in the same two directions. -/
def UniformAt (r : A → A → Prop) (e : I → A) (x : A) : Prop :=
  ∀ a b, (r x (e a) ↔ r x (e b)) ∧ (r (e a) x ↔ r (e b) x)

private theorem third [Fintype I] (large : 2 < Fintype.card I) (i j : I) :
    ∃ z, z ≠ i ∧ z ≠ j := by
  obtain ⟨z,hz⟩ := (Set.ne_univ_iff_exists_notMem _).mp (pair_not_univ large i j)
  exact ⟨z,fun h => hz (Or.inl h),fun h => hz (Or.inr h)⟩

/-- A tagged point cannot see the whole copy uniformly. Otherwise the
complement of its port would be a nontrivial module of the prime quotient. -/
theorem not_uniform_of_tag [Fintype I] (prime : IsPrime H) (large : 2 < Fintype.card I)
    {e : I → A} {x : A} {i : I} (tag : HasTag H r e x i) : ¬UniformAt r e x := by
  intro all
  have modRest : IsModule H {a | a ≠ i} := by
    intro a ha b hb z hz
    have zi : z = i := Classical.byContradiction (fun h => hz h)
    subst z
    exact ⟨(tag a ha).2.symm.trans ((all a b).2.trans (tag b hb).2),
      (tag a ha).1.symm.trans ((all a b).1.trans (tag b hb).1)⟩
  rcases prime _ modRest with small | full
  · obtain ⟨j,ji,_⟩ := third large i i
    obtain ⟨z,zi,zj⟩ := third large i j
    exact zj (small zi ji)
  · exact (Set.eq_univ_iff_forall.mp full i) rfl

/-- A substitution in which every quotient copy has tagged extensions
has no quotient copy contained inside one child. -/
theorem free_of_tagged_copies [Fintype I] (P : Substitution H r) (prime : IsPrime H)
    (large : 2 < Fintype.card I) (tags : ∀ (e : I ↪ A), IsCopy H r e →
      ∀ x, ∃ i, HasTag H r e x i) : FreeChildren P := by
  intro e he i inside
  obtain ⟨j,ji,_⟩ := third large i i
  obtain ⟨x,hx⟩ := P.onto j
  obtain ⟨v,hv⟩ := tags e he x
  apply not_uniform_of_tag prime large hv
  intro a b
  have diff (k : I) : P.port x ≠ P.port (e k) := by rw [hx,inside]; exact ji
  constructor
  · rw [P.cross (diff a),P.cross (diff b),inside a,inside b]
  · rw [P.cross (diff a).symm,P.cross (diff b).symm,inside a,inside b]

/-- A rigid quotient has only the identity automorphism on the named ports. -/
def IsRigid (H : I → I → Prop) : Prop :=
  ∀ σ : I ≃ I, (∀ i j, H (σ i) (σ j) ↔ H i j) → ∀ i, σ i = i

/-- For a rigid prime quotient, each labelled induced copy is a section
of the original port map. -/
theorem rigid_copy_port [Finite I] (P : Substitution H r) (prime : IsPrime H)
    (rigid : IsRigid H) (free : FreeChildren P) (hirr : ∀ i, ¬H i i)
    (e : I ↪ A) (he : IsCopy H r e) (i : I) : P.port (e i) = i := by
  classical
  let f : I → I := fun j => P.port (e j)
  have inj : Function.Injective f := port_injective P prime free e he
  let σ : I ≃ I := Equiv.ofBijective f ⟨inj,Finite.injective_iff_surjective.mp inj⟩
  apply rigid σ _ i
  intro a b
  by_cases same : a=b
  · subst b
    exact iff_of_false (hirr _) (hirr _)
  · exact (P.cross (fun h => same (inj h))).symm.trans (he a b)

#print axioms tag_unique
#print axioms port_injective
#print axioms anchored_substitution
#print axioms local_rules
#print axioms free_of_tagged_copies
#print axioms rigid_copy_port

/-- A tuple assigned to prescribed ports has the correct off-diagonal
relations and uses different vertices at different ports. -/
def Fits {J : Type*} (H : I → I → Prop) (r : A → A → Prop)
    (label : J → I) (f : J → A) : Prop :=
  ∀ a b, label a ≠ label b → f a ≠ f b ∧ (r (f a) (f b) ↔ H (label a) (label b))

/-- For arbitrary multiplicities at the ports, off-diagonal observations
characterize the named fibers of a rigid prime whenever each port is sampled. -/
theorem fits_iff_ports [Fintype I] {J : Type*} (P : Substitution H r)
    (prime : IsPrime H) (rigid : IsRigid H) (large : 2 < Fintype.card I)
    (free : FreeChildren P) (hirr : ∀ i, ¬H i i) (irr : ∀ x, ¬r x x)
    (label : J → I) (onto : Function.Surjective label) (f : J → A) :
    Fits H r label f ↔ ∀ j, P.port (f j) = label j := by
  classical
  constructor
  · intro fits
    let rep : I → J := fun i => Classical.choose (onto i)
    have atPort (i : I) : label (rep i) = i := Classical.choose_spec (onto i)
    let e : I ↪ A := ⟨fun i => f (rep i),by
      intro i j same
      by_contra h
      exact (fits (rep i) (rep j) (by simpa only [atPort] using h)).1 same⟩
    have he : IsCopy H r e := by
      intro i j
      by_cases same : i=j
      · subst j
        exact iff_of_false (irr _) (hirr _)
      · have h := (fits (rep i) (rep j) (by simpa only [atPort] using same)).2
        change r (f (rep i)) (f (rep j)) ↔ H i j
        simpa only [atPort] using h
    have anchored := rigid_copy_port P prime rigid free hirr e he
    intro a
    have correct : HasTag H r e (f a) (label a) := by
      intro j different
      have diff : label a ≠ label (rep j) := by simpa only [atPort] using different.symm
      change (r (f a) (f (rep j)) ↔ H (label a) j) ∧ (r (f (rep j)) (f a) ↔ H j (label a))
      simpa only [atPort] using And.intro (fits a (rep j) diff).2 (fits (rep j) a diff.symm).2
    exact tag_unique prime large (port_has_tag P e anchored _) correct
  · intro assigned a b ne
    have distinct : P.port (f a) ≠ P.port (f b) := by simpa only [assigned] using ne
    exact ⟨fun eq => distinct (congrArg P.port eq),by simpa only [assigned] using P.cross distinct⟩

/-- The vertex type of one named child and the relation it inherits. -/
abbrev Child (P : Substitution H r) (i : I) := {x : A // P.port x = i}

abbrev childRel (P : Substitution H r) (i : I) (x y : Child P i) : Prop := r x.val y.val

noncomputable def childSize (P : Substitution H r) (i : I) : ℕ := Nat.card (Child P i)

private def assignmentEquiv {J : Type*} (P : Substitution H r) (label : J → I) :
    {f : J → A // ∀ j, P.port (f j) = label j} ≃ ((j : J) → Child P (label j)) where
  toFun f j := ⟨f.val j,f.property j⟩
  invFun f := ⟨fun j => (f j).val,fun j => (f j).property⟩
  left_inv _ := rfl
  right_inv _ := rfl

theorem assignment_card [Fintype A] {J : Type*} [Fintype J]
    (P : Substitution H r) (label : J → I) :
    Nat.card {f : J → A // ∀ j, P.port (f j) = label j} = ∏ j, childSize P (label j) := by
  classical
  rw [Nat.card_congr (assignmentEquiv P label),Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [childSize,Nat.card_eq_fintype_card]

theorem childSize_pos [Finite A] (P : Substitution H r) (i : I) : 0 < childSize P i := by
  obtain ⟨x,hx⟩ := P.onto i
  let _ : Nonempty (Child P i) := ⟨⟨x,hx⟩⟩
  exact Nat.card_pos

#print axioms fits_iff_ports
#print axioms assignment_card

abbrev Other (i : I) := {j : I // j ≠ i}

def expansionLabel (i : I) (B : Type*) : Other i ⊕ B → I := Sum.elim Subtype.val (fun _ => i)

theorem expansionLabel_onto (i : I) {B : Type*} (root : B) :
    Function.Surjective (expansionLabel i B) := by
  intro j
  by_cases same : j=i
  · exact ⟨Sum.inr root,same.symm⟩
  · exact ⟨Sum.inl ⟨j,same⟩,rfl⟩

def Within {B : Type*} (T : B → B → Prop) (r : A → A → Prop)
    (i : I) (f : Other i ⊕ B → A) : Prop :=
  Function.Injective (fun v => f (Sum.inr v)) ∧ IsCopy T r (fun v => f (Sum.inr v))

private def expandedEquiv {B : Type*} (P : Substitution H r) (i : I) (T : B → B → Prop) :
    {f : Other i ⊕ B → A // (∀ w, P.port (f w) = expansionLabel i B w) ∧ Within T r i f} ≃
      ((j : Other i) → Child P j.val) × (T ↪r childRel P i) where
  toFun f := (fun j => ⟨f.val (Sum.inl j),f.property.1 (Sum.inl j)⟩,
    {toEmbedding := ⟨fun v => ⟨f.val (Sum.inr v),f.property.1 (Sum.inr v)⟩,
       fun _ _ eq => f.property.2.1 (congrArg Subtype.val eq)⟩
     map_rel_iff' := fun {_ _} => f.property.2.2 _ _})
  invFun a := ⟨Sum.elim (fun j => (a.1 j).val) (fun v => (a.2 v).val),by
    constructor
    · intro w
      cases w with
      | inl j => exact (a.1 j).property
      | inr v => exact (a.2 v).property
    · exact ⟨fun _ _ eq => a.2.injective (Subtype.ext eq),fun _ _ => a.2.map_rel_iff⟩⟩
  left_inv f := by
    apply Subtype.ext
    funext w
    cases w <;> rfl
  right_inv a := by
    apply Prod.ext
    · rfl
    · apply RelEmbedding.ext
      intro b
      rfl

/-- In a pattern with a test on one port and one point in every other
port, assignment multiplicity is the test embedding count multiplied by
the independent representative counts in the remaining ports. -/
theorem expanded_card [Fintype I] [DecidableEq I] [Fintype A] {B : Type*} [Fintype B]
    (P : Substitution H r) (i : I) (T : B → B → Prop) :
    Nat.card {f : Other i ⊕ B → A // (∀ w, P.port (f w) = expansionLabel i B w) ∧ Within T r i f} =
      (∏ j : Other i, childSize P j.val) * Nat.card (T ↪r childRel P i) := by
  classical
  rw [Nat.card_congr (expandedEquiv P i T),Nat.card_prod]
  congr 1
  rw [Nat.card_eq_fintype_card,Fintype.card_pi]
  simp only [childSize,Nat.card_eq_fintype_card]

#print axioms expanded_card

private def sigmaPort (P : Substitution H r) : A ≃ ((i : I) × Child P i) where
  toFun x := ⟨P.port x,⟨x,rfl⟩⟩
  invFun x := x.2.val
  left_inv _ := rfl
  right_inv x := by
    rcases x with ⟨i,⟨x,hx⟩⟩
    subst i
    rfl

/-- Isomorphic corresponding children induce an isomorphism of the whole
substitutions by preserving the port and applying the child isomorphism. -/
def assembleIso {A' : Type*} {s : A' → A' → Prop}
    (P : Substitution H r) (Q : Substitution H s)
    (iso : ∀ i, childRel P i ≃r childRel Q i) : r ≃r s := by
  let E := (sigmaPort P).trans ((Equiv.sigmaCongrRight (fun i => (iso i).toEquiv)).trans
    (sigmaPort Q).symm)
  have comps (i j : I) (x : Child P i) (y : Child P j) :
      s ((iso i x).val) ((iso j y).val) ↔ r x.val y.val := by
    by_cases same : i=j
    · subst j
      exact (iso i).map_rel_iff
    · have a : P.port x.val ≠ P.port y.val := by rw [x.property,y.property]; exact same
      have b : Q.port (iso i x).val ≠ Q.port (iso j y).val := by
        rw [(iso i x).property,(iso j y).property]; exact same
      rw [Q.cross b,P.cross a,(iso i x).property,(iso j y).property,x.property,y.property]
  exact {toEquiv := E, map_rel_iff' := fun {x y} => comps _ _ ⟨x,rfl⟩ ⟨y,rfl⟩}

#print axioms assembleIso

section Cancellation

open scoped Classical

/-- Pattern positions sent to one particular port. -/
abbrev Positions {B : Type*} (label : B → I) (i : I) := {b : B // label b = i}

abbrev positionRel {B : Type*} (T : B → B → Prop) (label : B → I) (i : I)
    (a b : Positions label i) : Prop := T a.val b.val

private def embeddingLabel {B : Type*} (P : Substitution H r) {T : B → B → Prop}
    (e : T ↪r r) : B → I := fun b => P.port (e b)

def portCompatible {B : Type*} (H : I → I → Prop) (T : B → B → Prop) (label : B → I) :=
  ∀ a b, label a ≠ label b → (H (label a) (label b) ↔ T a b)

private def glueParts {B : Type*} (P : Substitution H r) {T : B → B → Prop}
    {label : B → I} (cross : portCompatible H T label)
    (g : ∀ i, positionRel T label i ↪r childRel P i) : T ↪r r := by
  have inj (i j : I) (x : Positions label i) (y : Positions label j)
      (eq : (g i x).val = (g j y).val) : x.val = y.val := by
    have same : i = j := (g i x).property.symm.trans ((congrArg P.port eq).trans (g j y).property)
    subst j
    exact congrArg Subtype.val ((g i).injective (Subtype.ext eq))
  have maps (i j : I) (x : Positions label i) (y : Positions label j) :
      r (g i x).val (g j y).val ↔ T x.val y.val := by
    by_cases same : i=j
    · subst j
      exact (g i).map_rel_iff
    · have d1 : P.port (g i x).val ≠ P.port (g j y).val := by
        rw [(g i x).property,(g j y).property]; exact same
      have d2 : label x.val ≠ label y.val := by rw [x.property,y.property]; exact same
      calc r (g i x).val (g j y).val ↔ H (P.port (g i x).val) (P.port (g j y).val) := P.cross d1
           _ ↔ H i j := by rw [(g i x).property,(g j y).property]
           _ ↔ T x.val y.val := by simpa only [x.property,y.property] using cross x.val y.val d2
  exact {toFun := fun b => (g (label b) ⟨b,rfl⟩).val
         inj' := fun {a b} eq => inj _ _ ⟨a,rfl⟩ ⟨b,rfl⟩ eq
         map_rel_iff' := fun {a b} => maps _ _ ⟨a,rfl⟩ ⟨b,rfl⟩}

private def splitParts {B : Type*} (P : Substitution H r) {T : B → B → Prop}
    {label : B → I} (e : T ↪r r) (assigned : embeddingLabel P e = label) (i : I) :
    positionRel T label i ↪r childRel P i where
  toFun b := ⟨e b.val,(congrFun assigned b.val).trans b.property⟩
  inj' := fun _ _ eq => Subtype.ext (e.injective (congrArg Subtype.val eq))
  map_rel_iff' := fun {_ _} => e.map_rel_iff

private def partsEquiv {B : Type*} (P : Substitution H r) (T : B → B → Prop)
    (label : B → I) (cross : portCompatible H T label) :
    {e : T ↪r r // embeddingLabel P e = label} ≃
      (∀ i, positionRel T label i ↪r childRel P i) where
  toFun e := splitParts P e.val e.property
  invFun g := ⟨glueParts P cross g,funext (fun b => (g (label b) ⟨b,rfl⟩).property)⟩
  left_inv e := by
    apply Subtype.ext
    apply RelEmbedding.ext
    intro b
    rfl
  right_inv g := by
    funext i
    apply RelEmbedding.ext
    intro b
    apply Subtype.ext
    rcases b with ⟨b,hb⟩
    subst i
    rfl

noncomputable def portContribution [Fintype I] {B : Type*} (P : Substitution H r)
    (T : B → B → Prop) (label : B → I) : ℕ :=
  if portCompatible H T label then ∏ i, Nat.card (positionRel T label i ↪r childRel P i) else 0

private theorem portContribution_eq [Fintype I] {B : Type*} (P : Substitution H r)
    (T : B → B → Prop) (label : B → I) :
    Nat.card {e : T ↪r r // embeddingLabel P e = label} = portContribution P T label := by
  classical
  unfold portContribution
  split_ifs with cross
  · rw [Nat.card_congr (partsEquiv P T label cross),Nat.card_pi]
  · have empty : IsEmpty {e : T ↪r r // embeddingLabel P e = label} := by
      constructor
      intro e
      apply cross
      intro a b ne
      have left : P.port (e.val a) = label a := congrFun e.property a
      have right : P.port (e.val b) = label b := congrFun e.property b
      have diff : P.port (e.val a) ≠ P.port (e.val b) := by rwa [left,right]
      rw [←left,←right,←P.cross diff]
      exact e.val.map_rel_iff
    exact @Nat.card_of_isEmpty _ empty

/-- Label each pattern vertex by its image port. The total embedding count
sums the independent within-port counts over portCompatible label assignments. -/
theorem substitution_count [Fintype I] [Fintype A] {B : Type*} [Fintype B] (P : Substitution H r)
    (T : B → B → Prop) :
    Nat.card (T ↪r r) = ∑ label : B → I, portContribution P T label := by
  classical
  rw [Nat.card_congr (Equiv.sigmaFiberEquiv (@embeddingLabel _ _ H r B P T)).symm,Nat.card_sigma]
  exact Finset.sum_congr rfl (fun label _ => portContribution_eq P T label)

private theorem constant_portContribution [Fintype I] {B : Type*} (P : Substitution H r)
    (T : B → B → Prop) (i : I) :
    portContribution P T (fun _ => i) = Nat.card (T ↪r childRel P i) := by
  classical
  let label : B → I := fun _ => i
  have ok : portCompatible H T label := fun _ _ ne => (ne rfl).elim
  change portContribution P T label = _
  rw [portContribution,ite_eq_left ok]
  rw [Finset.prod_eq_single i]
  · let iso : positionRel T label i ≃r T :=
      ⟨Equiv.subtypeUnivEquiv (fun _ => rfl),Iff.rfl⟩
    exact Nat.card_congr (iso.relEmbeddingCongr (RelIso.refl _))
  · intro j _ ne
    have empty : IsEmpty (Positions label j) := ⟨fun z => ne z.property.symm⟩
    apply Nat.card_eq_one_iff_exists.mpr
    refine ⟨RelEmbedding.ofIsEmpty _ _,?_⟩
    intro y
    apply RelEmbedding.ext
    intro x
    exact (empty.false x).elim
  · simp

/-- In arbitrary finite substitutions with the same quotient and isomorphic
children off one port, equality of all whole pattern counts through k forces
the missing child's own pattern counts through k. -/
theorem cancel_child [Fintype I] [Fintype A] {A' : Type*} [Fintype A'] {s : A' → A' → Prop}
    (P : Substitution H r) (Q : Substitution H s) (i : I) (k : ℕ)
    (known : ∀ j, j ≠ i → Nonempty (childRel P j ≃r childRel Q j))
    (whole : ∀ (B : Type) [Fintype B] (T : B → B → Prop), Fintype.card B ≤ k →
      Nat.card (T ↪r r) = Nat.card (T ↪r s)) :
    ∀ (B : Type) [Fintype B] (T : B → B → Prop), Fintype.card B ≤ k →
      Nat.card (T ↪r childRel P i) = Nat.card (T ↪r childRel Q i) := by
  classical
  have go (m : ℕ) : ∀ (B : Type) [Fintype B] (T : B → B → Prop), Fintype.card B = m → m ≤ k →
      Nat.card (T ↪r childRel P i) = Nat.card (T ↪r childRel Q i) := by
    induction m using Nat.strong_induction_on with
    | ind m ih =>
      intro B inst T size bound
      let single : B → I := fun _ => i
      have total := whole B T (size.le.trans bound)
      rw [substitution_count P,substitution_count Q] at total
      have others :
          ∑ label ∈ Finset.univ.erase single, portContribution P T label =
            ∑ label ∈ Finset.univ.erase single, portContribution Q T label := by
        apply Finset.sum_congr rfl
        intro label hlabel
        have different := (Finset.mem_erase.mp hlabel).1
        obtain ⟨b,hb⟩ : ∃ b, label b ≠ i := by
          by_contra! eq
          exact different (funext eq)
        have lt : Fintype.card (Positions label i) < Fintype.card B := by
          apply Fintype.card_lt_of_injective_not_surjective Subtype.val Subtype.val_injective
          intro onto
          obtain ⟨z,hz⟩ := onto b
          exact hb (hz ▸ z.property)
        unfold portContribution
        split_ifs with compat
        · apply Finset.prod_congr rfl
          intro j _
          by_cases isLast : j=i
          · subst j
            exact ih _ (lt.trans_eq size) (Positions label i) (positionRel T label i) rfl
              (lt.le.trans (size.le.trans bound))
          · obtain ⟨iso⟩ := known j isLast
            exact Nat.card_congr ((RelIso.refl _).relEmbeddingCongr iso)
        · rfl
      rw [←Finset.sum_erase_add _ (portContribution P T) (Finset.mem_univ single),
        ←Finset.sum_erase_add _ (portContribution Q T) (Finset.mem_univ single),others] at total
      simpa only [single,constant_portContribution] using Nat.add_left_cancel total
  exact fun B _ T bound => go _ B T rfl bound

#print axioms substitution_count
#print axioms cancel_child

end Cancellation

theorem sum_childSize [Fintype I] [Fintype A] (P : Substitution H r) :
    (∑ i, childSize P i) = Fintype.card A := by
  classical
  rw [←Nat.card_eq_fintype_card,Nat.card_congr (sigmaPort P),Nat.card_sigma]
  rfl

/-- Each unselected port contributes at least one point to the total. -/
theorem selected_budget [Fintype I] [Fintype A] (P : Substitution H r) (U : Finset I) :
    (∑ i ∈ U, childSize P i) + (Fintype.card I - U.card) ≤ Fintype.card A := by
  classical
  have outside : Uᶜ.card ≤ ∑ j ∈ Uᶜ, childSize P j := by
    simpa using Finset.sum_le_sum (s:=Uᶜ) (f:=fun _ => 1) (g:=childSize P)
      (fun j _ => childSize_pos P j)
  have joint := Finset.sum_add_sum_compl U (childSize P)
  rw [sum_childSize] at joint
  rw [Finset.card_compl] at outside
  omega

#print axioms selected_budget

end DeckLocal.Prime

