import Mathlib.Tactic
import Mathlib.Logic.Relation

/-! A transitive orientation on three cyclic triples. Between two filled
cover ranks, closure forces the sum of their offsets into the outer rank.
An offset block on three labels is either constant or has a unique axis.
Consequently there is a unique cyclic bottom-middle-top incidence type
with no simultaneous reflection. -/

namespace DeckLocal.Twist.Cyclic

abbrev I := Fin 3
abbrev block := Fin 8

def present (b : block) (i : I) : Bool := b.val.testBit i.val
def missing (b : block) : block := ⟨7-b.val,by omega⟩
def singleton (b : block) (j : I) : Prop := ∀ i : I, present b i = decide (i=j)
def bloop (b : block) : Prop := b=0 ∨ b=7

def reflect (tx ty : I) (j : I) : I := ty - tx - j

def aligned (b : block) (tx ty : I) : Prop :=
  ∀ j, present b (reflect tx ty j) = present b j

def closed (u v w : block) : Prop :=
  ∀ i j : I, present u i → present v j → present w (i+j)

def reflection (u v w : block) : Prop :=
  ∃ a b c : I, aligned u a b ∧ aligned v b c ∧ aligned w a c

def oriented (u v w : block) : Prop :=
  ∃ i j h : I, singleton u i ∧ singleton v j ∧ singleton (missing w) h ∧ h≠i+j

instance (b : block) (i : I) : Decidable (singleton b i) := by unfold singleton; infer_instance
instance (b : block) : Decidable (bloop b) := by unfold bloop; infer_instance
instance (b : block) (tx ty : I) : Decidable (aligned b tx ty) := by unfold aligned; infer_instance
instance (u v w : block) : Decidable (closed u v w) := by unfold closed; infer_instance
instance (u v w : block) : Decidable (reflection u v w) := by unfold reflection; infer_instance
instance (u v w : block) : Decidable (oriented u v w) := by unfold oriented; infer_instance

/-- Every nonconstant offset block on three positions is a singleton or
the complement of one. Its center determines its reflections. -/
theorem axis_description (v : block) : bloop v ∨ ∃ i, singleton v i ∨ singleton (missing v) i := by
  have t : ∀ v : block, bloop v ∨ ∃ i, singleton v i ∨ singleton (missing v) i := by decide +kernel
  exact t v

def axis (b : block) (i : I) : Prop := singleton b i ∨ singleton (missing b) i

instance (b : block) (i : I) : Decidable (axis b i) := by unfold axis; infer_instance

private theorem ax_iff (b : block) (i x y : I) (hi : axis b i) :
    aligned b x y ↔ y=x+i+i := by
  have h : ∀ b : block, ∀ i x y : I, axis b i → (aligned b x y ↔ y=x+i+i) := by decide +kernel
  exact h b i x y hi

private theorem flat_all (v : block) (h : bloop v) (x y : I) : aligned v x y := by
  have a : ∀ v : block, bloop v → ∀ x y : I, aligned v x y := by decide +kernel
  exact a v h x y

private theorem align_from (v : block) (x : I) : ∃ y, aligned v x y := by
  rcases axis_description v with flat | ⟨i,h⟩
  · exact ⟨x,flat_all v flat _ _⟩
  · exact ⟨_,(ax_iff _ i _ _ h).mpr rfl⟩

private theorem align_to (v : block) (y : I) : ∃ x, aligned v x y := by
  rcases axis_description v with flat | ⟨i,h⟩
  · exact ⟨y,flat_all v flat _ _⟩
  · exact ⟨y-i-i,(ax_iff _ i _ _ h).mpr (by abel)⟩

theorem has_reflection_of_flat (u v w : block) (flat : bloop u ∨ bloop v ∨ bloop w) :
    reflection u v w := by
  rcases flat with hu | hv | hw
  · obtain ⟨c,hc⟩ := align_from w 0
    obtain ⟨b,hb⟩ := align_to v c
    exact ⟨0,b,c,flat_all u hu _ _,hb,hc⟩
  · obtain ⟨b,hb⟩ := align_from u 0
    obtain ⟨c,hc⟩ := align_from w 0
    exact ⟨0,b,c,hb,flat_all v hv _ _,hc⟩
  · obtain ⟨b,hb⟩ := align_from u 0
    obtain ⟨c,hc⟩ := align_from v b
    exact ⟨0,b,c,hb,hc,flat_all w hw _ _⟩

/-- Three nonconstant blocks have a simultaneous reflection exactly
when the two successive axes add to the outer axis. -/
theorem reflection_axes {u v w : block} {i j h : I} (a : axis u i) (b : axis v j) (c : axis w h) :
    reflection u v w ↔ h = i+j := by
  constructor
  · rintro ⟨x,y,z,hu,hv,hw⟩
    rw [ax_iff _ _ _ _ a] at hu
    rw [ax_iff _ _ _ _ b] at hv
    rw [ax_iff _ _ _ _ c] at hw
    have e : h+h=(i+j)+(i+j) := by
      subst y
      apply add_left_cancel (a := x)
      calc
        x+(h+h) = x+h+h := (add_assoc ..).symm
        _ = z := hw.symm
        _ = x+i+i+j+j := hv
        _ = x+((i+j)+(i+j)) := by abel
    have inj : ∀ p q : I, p+p=q+q → p=q := by decide +kernel
    exact inj _ _ e
  · rintro rfl
    refine ⟨0,i+i,(i+i)+j+j,(ax_iff _ _ _ _ a).mpr (by simp),
      (ax_iff _ _ _ _ b).mpr rfl,(ax_iff _ _ _ _ c).mpr ?_⟩
    abel

private theorem complement_add (i j k : I) : k≠i+j ↔ ∃ a b : I, a≠i ∧ b=j ∧ a+b=k := by
  have h : ∀ i j k : I, k≠i+j ↔ ∃ a b : I, a≠i ∧ b=j ∧ a+b=k := by decide +kernel
  exact h i j k

private theorem complements_full (i j k : I) : ∃ a b : I, a≠i ∧ b≠j ∧ a+b=k := by
  have h : ∀ i j k : I, ∃ a b : I, a≠i ∧ b≠j ∧ a+b=k := by decide +kernel
  exact h i j k

private theorem omit_iff {b : block} {i : I} (h : singleton (missing b) i) (j : I) :
    present b j = true ↔ j≠i := by
  have t : ∀ b : block, ∀ i, singleton (missing b) i → ∀ j, (present b j = true ↔ j≠i) := by decide +kernel
  exact t b i h j

private theorem sing_iff {b : block} {i : I} (h : singleton b i) (j : I) :
    present b j = true ↔ j=i := by rw [h j,decide_eq_true_eq]

/-- Among transitive three-layer orders invariant under simultaneous rotation,
the two consecutive incidences must be matchings and the outer incidence
a shifted double matching before every reflection can be excluded. -/
theorem classification {u v w : block} (trans : closed u v w) :
    ¬reflection u v w ↔ oriented u v w := by
  constructor
  · intro none
    have nf : ¬ (bloop u ∨ bloop v ∨ bloop w) := fun f => none (has_reflection_of_flat _ _ _ f)
    obtain ⟨i,hu⟩ := (axis_description u).resolve_left (fun x => nf (Or.inl x))
    obtain ⟨j,hv⟩ := (axis_description v).resolve_left (fun x => nf (Or.inr (Or.inl x)))
    obtain ⟨h,hw⟩ := (axis_description w).resolve_left (fun x => nf (Or.inr (Or.inr x)))
    have diff : h≠i+j := fun eqq => none ((reflection_axes hu hv hw).mpr eqq)
    have two {a b : I} (ha : a≠b) : ∃ c : I, c≠a ∧ c≠b := by
      have t : ∀ a b : I, a≠b → ∃ c : I, c≠a ∧ c≠b := by decide +kernel
      exact t a b ha
    rcases hu with su | ou <;> rcases hv with sv | ov
    · have contains := trans i j ((sing_iff su _).mpr rfl) ((sing_iff sv _).mpr rfl)
      exact ⟨i,j,h,su,sv,hw.resolve_left (fun sw => diff ((sing_iff sw _).mp contains).symm),diff⟩
    · have all' (z : I) (hz : z≠i+j) : present w z := by
        obtain ⟨b,a,hn,he,eq⟩ := (complement_add j i z).mp (by simpa [add_comm] using hz)
        rw [←eq,add_comm]
        exact trans a b ((sing_iff su _).mpr he) ((omit_iff ov _).mpr hn)
      rcases hw with sw | ow
      · obtain ⟨z,hz,zh⟩ := two diff
        exact False.elim (hz ((sing_iff sw _).mp (all' z zh)))
      · exact False.elim (((omit_iff ow h).mp (all' h diff)) rfl)
    · have all' (z : I) (hz : z≠i+j) : present w z := by
        obtain ⟨a,b,hn,he,eq⟩ := (complement_add i j z).mp hz
        rw [←eq]
        exact trans a b ((omit_iff ou _).mpr hn) ((sing_iff sv _).mpr he)
      rcases hw with sw | ow
      · obtain ⟨z,hz,zh⟩ := two diff
        exact False.elim (hz ((sing_iff sw _).mp (all' z zh)))
      · exact False.elim (((omit_iff ow h).mp (all' h diff)) rfl)
    · have all' (z : I) : present w z := by
        obtain ⟨a,b,ha,hb,eq⟩ := complements_full i j z
        rw [←eq]
        exact trans a b ((omit_iff ou _).mpr ha) ((omit_iff ov _).mpr hb)
      rcases hw with sw | ow
      · obtain ⟨z,hn,_⟩ := two diff
        exact False.elim (hn ((sing_iff sw _).mp (all' z)))
      · exact False.elim (((omit_iff ow h).mp (all' h)) rfl)
  · rintro ⟨i,j,h,hu,hv,hw,neq⟩
    exact fun yes => neq ((reflection_axes (Or.inl hu) (Or.inl hv) (Or.inr hw)).mp yes)

#print axioms classification

end DeckLocal.Twist.Cyclic
