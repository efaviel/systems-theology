import OrderedCount

/-! Isomorphism classes of ordered lifts, with no assumption on the tail. -/
open scoped Classical
noncomputable section
namespace Paper7Threshold.Ordered

set_option maxHeartbeats 1600000
variable {n : ℕ}

def Iso (G H : Families n) : Prop :=
  ∃ e : Equiv.Perm (Fin n), G.map e.finsetCongr.toEmbedding = H

theorem mapFront {p q : Prefix n} (e : Equiv.Perm (Fin n))
    (ha : (anchors p).map e.toEmbedding = anchors q)
    (hb : (tips p).map e.toEmbedding = tips q) :
    (front p).map e.finsetCongr.toEmbedding = front q := by
  ext s
  obtain ⟨t,rfl⟩ := e.finsetCongr.surjective s
  change e.finsetCongr.toEmbedding t ∈ _ ↔ _
  rw [Finset.mem_map',frontMem,frontMem]
  change crossing p t ↔ crossing q (t.map e.toEmbedding)
  unfold crossing
  rw [←ha,←hb,Finset.map_subset_map,Finset.card_map]
  simp
  intro _ _
  constructor
  · rintro ⟨b,hb,ht⟩
    exact ⟨e b,by simpa using hb,by simpa using ht⟩
  · rintro ⟨b,hb,ht⟩
    exact ⟨e.symm b,hb,ht⟩

theorem mapLift {p q : Prefix n} (G : Families (n-4))
    (e : Equiv.Perm (Fin n)) (f : Equiv.Perm (Fin (n-4)))
    (ha : (anchors p).map e.toEmbedding = anchors q)
    (hb : (tips p).map e.toEmbedding = tips q)
    (ht : ∀ i, e (tailLabel p i) = tailLabel q (f i)) :
    (make p G).map e.finsetCongr.toEmbedding = make q (G.map f.finsetCongr.toEmbedding) := by
  rw [make,make, Finset.map_union,mapFront e ha hb]
  congr 1
  apply Finset.map_comm
  intro s
  change (s.map (tailLabel p)).map e.toEmbedding =
    (s.map f.toEmbedding).map (tailLabel q)
  exact Finset.map_comm ht

/-- The restriction of a permutation to the relabelled tail. -/
theorem restrictLabels {p q : Prefix n} (e : Equiv.Perm (Fin n))
    (ha : (anchors p).map e.toEmbedding = anchors q)
    (hb : (tips p).map e.toEmbedding = tips q) :
    ∃ f : Equiv.Perm (Fin (n-4)), ∀ i, e (tailLabel p i) = tailLabel q (f i) := by
  have h : ∀ x, x ∈ (support p)ᶜ ↔ e x ∈ (support q)ᶜ := by
    intro x
    rw [Finset.mem_compl, Finset.mem_compl, support,support,←ha,←hb,←Finset.map_union]
    exact not_congr (Finset.mem_map' _).symm
  let g : ↥((support p)ᶜ) ≃ ↥((support q)ᶜ) := e.subtypeEquiv h
  refine ⟨(tailEquiv p).trans (g.trans (tailEquiv q).symm),?_⟩
  intro i
  change e (tailEquiv p i).val =
    (tailEquiv q ((tailEquiv q).symm (g (tailEquiv p i)))).val
  rw [Equiv.apply_symm_apply]
  rfl

theorem movePrefix (p : Prefix n) (e : Equiv.Perm (Fin n)) :
    ∃ q : Prefix n, (anchors p).map e.toEmbedding = anchors q ∧
      (tips p).map e.toEmbedding = tips q := by
  let x : Pairs (Finset.univ : Ground n) :=
    ⟨(anchors p).map e.toEmbedding,Finset.mem_powersetCard.mpr
      ⟨Finset.subset_univ _,by rw [Finset.card_map,anchorCard]⟩⟩
  have sub : (tips p).map e.toEmbedding ⊆ x.valᶜ := by
    intro b hb
    obtain ⟨a,h,rfl⟩ := Finset.mem_map.mp hb
    apply Finset.mem_compl.mpr
    exact fun k => away p h ((Finset.mem_map' _).mp k)
  let y : Pairs x.valᶜ :=
    ⟨(tips p).map e.toEmbedding,Finset.mem_powersetCard.mpr
      ⟨sub,by rw [Finset.card_map,tipCard]⟩⟩
  exact ⟨⟨x,y⟩,rfl,rfl⟩

abbrev Pieces (p : Prefix n) := ↥(anchors p) ⊕ ↥(tips p) ⊕ Fin (n-4)

def place (p : Prefix n) : Pieces p ≃ Fin n :=
  Equiv.ofBijective (Sum.elim Subtype.val (Sum.elim Subtype.val (tailLabel p))) (by
    apply (Fintype.bijective_iff_surjective_and_card _).mpr
    constructor
    · intro x
      by_cases a : x ∈ anchors p
      · exact ⟨.inl ⟨x,a⟩,rfl⟩
      by_cases b : x ∈ tips p
      · exact ⟨.inr (.inl ⟨x,b⟩),rfl⟩
      have out : x ∈ (support p)ᶜ := by simp [support,a,b]
      obtain ⟨i,h⟩ := (tailEquiv p).surjective ⟨x,out⟩
      exact ⟨.inr (.inr i),congrArg Subtype.val h⟩
    · have le := Finset.card_le_univ (support p)
      rw [supportCard,Fintype.card_fin] at le
      simp only [Pieces,Fintype.card_sum,Fintype.card_coe,anchorCard,tipCard,Fintype.card_fin]
      omega)

/-- Every permutation between two tails extends after choosing arbitrary
    bijections of the two anchor sets and the two tip sets. -/
theorem extendLabels (p q : Prefix n) (f : Equiv.Perm (Fin (n-4))) :
    ∃ e : Equiv.Perm (Fin n), (anchors p).map e.toEmbedding = anchors q ∧
      (tips p).map e.toEmbedding = tips q ∧ ∀ i, e (tailLabel p i) = tailLabel q (f i) := by
  let a : ↥(anchors p) ≃ ↥(anchors q) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,anchorCard,anchorCard])
  let b : ↥(tips p) ≃ ↥(tips q) := Fintype.equivOfCardEq
    (by rw [Fintype.card_coe,Fintype.card_coe,tipCard,tipCard])
  let g : Pieces p ≃ Pieces q := Equiv.sumCongr a (Equiv.sumCongr b f)
  let e := (place p).symm.trans (g.trans (place q))
  have run (z : Pieces p) : e (place p z) = place q (g z) := by
    simp [e]
  refine ⟨e,?_,?_,?_⟩
  · apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map,anchorCard,anchorCard])
    intro y hy
    obtain ⟨x,h,rfl⟩ := Finset.mem_map.mp hy
    change e (place p (.inl ⟨x,h⟩)) ∈ anchors q
    rw [run]
    exact (a ⟨x,h⟩).property
  · apply Finset.eq_of_subset_of_card_le _ (by rw [Finset.card_map,tipCard,tipCard])
    intro y hy
    obtain ⟨x,h,rfl⟩ := Finset.mem_map.mp hy
    change e (place p (.inr (.inl ⟨x,h⟩))) ∈ tips q
    rw [run]
    exact (b ⟨x,h⟩).property
  · intro i
    exact run (.inr (.inr i))

theorem isoIff (hn : 8 ≤ n) (p q : Prefix n) (G H : Families (n-4)) :
    Iso (make p G) (make q H) ↔ Iso G H := by
  constructor
  · rintro ⟨e,he⟩
    obtain ⟨r,ha,hb⟩ := movePrefix p e
    obtain ⟨f,ht⟩ := restrictLabels e ha hb
    rw [mapLift G e f ha hb ht] at he
    exact ⟨f,(uniqueParts hn he).2⟩
  · rintro ⟨f,rfl⟩
    obtain ⟨e,ha,hb,ht⟩ := extendLabels p q f
    exact ⟨e,mapLift G e f ha hb ht⟩

theorem isoRefl (G : Families n) : Iso G G := by
  refine ⟨Equiv.refl _,?_⟩
  have h : (Equiv.refl (Fin n)).finsetCongr.toEmbedding =
      Function.Embedding.refl (Ground n) := by
    apply Function.Embedding.ext
    intro s
    change s.map (Function.Embedding.refl _) = s
    simp
  rw [h]
  simp

theorem isoSymm {G H : Families n} (h : Iso G H) : Iso H G := by
  obtain ⟨e,rfl⟩ := h
  exact ⟨e.symm,e.finsetCongr.finsetCongr.symm_apply_apply G⟩

theorem isoTrans {G H K : Families n} (h : Iso G H) (g : Iso H K) : Iso G K := by
  obtain ⟨e,rfl⟩ := h
  obtain ⟨f,rfl⟩ := g
  refine ⟨e.trans f,?_⟩
  rw [Finset.map_map]
  congr 1
  apply Function.Embedding.ext
  intro s
  exact (Finset.map_map e.toEmbedding f.toEmbedding s).symm

#print axioms mapLift
#print axioms isoIff
#print axioms isoRefl
#print axioms isoSymm
#print axioms isoTrans

end Paper7Threshold.Ordered
