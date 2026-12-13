import Mathlib

/-! Two-sided row profiles of finite directed binary relations. A set of m
distinct words can be separated by at most m-1 of their coordinates. -/

namespace DeckLocal.RigidCore

open Finset

variable {A I V : Type*}

def Separates (word : A → I → V) (S : Finset A) (C : Finset I) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, (∀ i ∈ C, word x i = word y i) → x = y

theorem few_coordinates (word : A → I → V) (S : Finset A) (C : Finset I)
    (h : Separates word S C) :
    ∃ D ⊆ C, D.card ≤ S.card - 1 ∧ Separates word S D := by
  classical
  induction S using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,by simp,by simp [Separates]⟩
  | @insert x S hx ih =>
    have old : Separates word S C := fun a ha b hb h' =>
      h a (mem_insert_of_mem ha) b (mem_insert_of_mem hb) h'
    obtain ⟨D,hDC,sz,sep⟩ := ih old
    by_cases collision : ∃ y ∈ S, ∀ i ∈ D, word x i = word y i
    · obtain ⟨y,hy,xy⟩ := collision
      have diff : ∃ i ∈ C, word x i ≠ word y i := by
        by_contra! same
        exact hx ((h x (mem_insert_self ..) y (mem_insert_of_mem hy) same).symm ▸ hy)
      obtain ⟨t,ht,neq⟩ := diff
      refine ⟨insert t D, insert_subset ht hDC, ?_, ?_⟩
      · have non := card_pos.mpr (show S.Nonempty from ⟨y,hy⟩)
        have hi := card_insert_le t D
        rw [card_insert_of_notMem hx]
        omega
      · have cross (z : A) (hz : z ∈ S) (he : ∀ i ∈ insert t D, word x i = word z i) : False := by
          have ey : y = z := sep y hy z hz (fun i hi =>
            (xy i hi).symm.trans (he i (mem_insert_of_mem hi)))
          exact neq (ey ▸ he t (mem_insert_self ..))
        intro a ha b hb he
        rcases mem_insert.mp ha with hax | haS
        · subst a
          rcases mem_insert.mp hb with hbx | hbS
          · exact hbx.symm
          · exact False.elim (cross _ hbS he)
        · rcases mem_insert.mp hb with hbx | hbS
          · subst b
            exact False.elim (cross _ haS (fun i hi => (he i hi).symm))
          · exact sep _ haS _ hbS (fun i hi => he i (mem_insert_of_mem hi))
    · refine ⟨D,hDC,?_,?_⟩
      · rw [card_insert_of_notMem hx]
        omega
      · intro a ha b hb he
        rcases mem_insert.mp ha with hax | haS
        · subst a
          rcases mem_insert.mp hb with hbx | hbS
          · exact hbx.symm
          · exact False.elim (collision ⟨_,hbS,he⟩)
        · rcases mem_insert.mp hb with hbx | hbS
          · subst b
            exact False.elim (collision ⟨_,haS,fun i hi => (he i hi).symm⟩)
          · exact sep _ haS _ hbS he

def profile (r : A → A → Prop) (x z : A) : Prop × Prop := (r x z, r z x)

def TwinFree (r : A → A → Prop) : Prop := Function.Injective (profile r)

/-- Every smaller cardinality occurs as a twin-free induced substructure
of a finite twin-free binary relation. -/
theorem thin_to_card (r : A → A → Prop) (S : Finset A)
    (good : Separates (profile r) S S) (d : ℕ) (hd : d ≤ S.card) :
    ∃ T ⊆ S, T.card = d ∧ Separates (profile r) T T := by
  classical
  induction S using Finset.strongInductionOn with
  | _ S ih =>
    by_cases eq : S.card = d
    · exact ⟨S,Subset.rfl,eq,good⟩
    obtain ⟨C,hCS,hc,hsep⟩ := few_coordinates (profile r) S S good
    have less : C.card < S.card := by omega
    obtain ⟨v,hv,hvC⟩ := Finset.exists_mem_notMem_of_card_lt_card less
    let U := S.erase v
    have us : U ⊂ S := erase_ssubset hv
    have cu : C ⊆ U := fun z hz => mem_erase.mpr ⟨fun h => hvC (h ▸ hz),hCS hz⟩
    have gu : Separates (profile r) U U := fun a ha b hb e =>
      hsep a (mem_of_mem_erase ha) b (mem_of_mem_erase hb) (fun i hi => e i (cu hi))
    have ud : d ≤ U.card := by
      have hcard := card_erase_add_one hv
      dsimp [U]
      omega
    obtain ⟨T,tu,ct,st⟩ := ih U us gu ud
    exact ⟨T,tu.trans (erase_subset ..),ct,st⟩

noncomputable def profiles [Fintype A] (r : A → A → Prop) : Finset (A → Prop × Prop) := by
  classical exact univ.image (profile r)

abbrev Classes [Fintype A] (r : A → A → Prop) := ↥(profiles r)

noncomputable def classOf [Fintype A] (r : A → A → Prop) (x : A) : Classes r :=
  ⟨profile r x, by classical exact mem_image.mpr ⟨x,mem_univ x,rfl⟩⟩

theorem class_onto [Fintype A] (r : A → A → Prop) : Function.Surjective (classOf r) := by
  classical
  intro u
  obtain ⟨x,_,h⟩ := Finset.mem_image.mp u.property
  exact ⟨x,Subtype.ext h⟩

noncomputable def representative [Fintype A] (r : A → A → Prop) (u : Classes r) : A :=
  Classical.choose (class_onto r u)

theorem class_rep [Fintype A] (r : A → A → Prop) (u : Classes r) :
    classOf r (representative r u) = u := Classical.choose_spec (class_onto r u)

noncomputable def quotientRel [Fintype A] (r : A → A → Prop) (u v : Classes r) : Prop :=
  r (representative r u) (representative r v)

theorem quotient_pull [Fintype A] (r : A → A → Prop) (x y : A) :
    quotientRel r (classOf r x) (classOf r y) ↔ r x y := by
  have hx := congrArg Subtype.val (class_rep r (classOf r x))
  have hy := congrArg Subtype.val (class_rep r (classOf r y))
  exact Iff.of_eq ((congrArg Prod.fst (congrFun hx (representative r (classOf r y)))).trans
    (congrArg Prod.snd (congrFun hy x)))

theorem quotient_twinFree [Fintype A] (r : A → A → Prop) : TwinFree (quotientRel r) := by
  intro u v e
  obtain ⟨x,rfl⟩ := class_onto r u
  obtain ⟨y,rfl⟩ := class_onto r v
  apply Subtype.ext
  funext z
  have h := congrFun e (classOf r z)
  apply Prod.ext
  · exact propext ((quotient_pull r x z).symm.trans ((Iff.of_eq (congrArg Prod.fst h)).trans
      (quotient_pull r y z)))
  · exact propext ((quotient_pull r z x).symm.trans ((Iff.of_eq (congrArg Prod.snd h)).trans
      (quotient_pull r z y)))

noncomputable def representatives [Fintype A] (r : A → A → Prop) : quotientRel r ↪r r where
  toFun := representative r
  inj' := fun u v h => (class_rep r u).symm.trans ((congrArg (classOf r) h).trans (class_rep r v))
  map_rel_iff' := Iff.rfl

theorem profile_of_copy {H : I → I → Prop} {r : A → A → Prop} (f : I → A)
    (copy : ∀ i j, r (f i) (f j) ↔ H i j) (i z : I) :
    profile r (f i) (f z) = profile H i z :=
  Prod.ext (propext (copy i z)) (propext (copy z i))

theorem copy_injective {H : I → I → Prop} {r : A → A → Prop} (free : TwinFree H)
    {f : I → A} (copy : ∀ i j, r (f i) (f j) ↔ H i j) : Function.Injective f := by
  intro a b eq
  apply free
  funext z
  rw [← profile_of_copy f copy a z, ← profile_of_copy f copy b z, eq]

theorem class_copy_injective [Fintype A] {H : I → I → Prop} {r : A → A → Prop}
    (free : TwinFree H) {f : I → A} (copy : ∀ i j, r (f i) (f j) ↔ H i j) :
    Function.Injective (classOf r ∘ f) :=
  copy_injective free (fun i j => (quotient_pull r (f i) (f j)).trans (copy i j))

theorem free_subcopy [Fintype A] (r : A → A → Prop) (free : TwinFree r)
    (d : ℕ) (hd : d ≤ Fintype.card A) :
    ∃ e : Fin d ↪ A, TwinFree (fun i j => r (e i) (e j)) := by
  classical
  have g : Separates (profile r) univ univ := fun _ _ _ _ eq =>
    free (funext fun a => eq a (mem_univ a))
  obtain ⟨S,_,size,sep⟩ := thin_to_card r univ g d (by simpa using hd)
  let φ : Fin d ≃ S := Fintype.equivOfCardEq (by simp [size])
  let e : Fin d ↪ A := φ.toEmbedding.trans (Function.Embedding.subtype _)
  refine ⟨e,fun a b h => φ.injective (Subtype.ext ?_)⟩
  apply sep _ (φ a).property _ (φ b).property
  intro z hz
  obtain ⟨i,hi⟩ := φ.surjective ⟨z,hz⟩
  have q := congrFun h i
  change profile r (φ a).val (φ i).val = profile r (φ b).val (φ i).val at q
  simpa only [hi] using q

#print axioms thin_to_card
#print axioms quotient_twinFree

end DeckLocal.RigidCore
